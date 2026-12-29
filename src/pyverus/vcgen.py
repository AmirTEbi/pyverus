"""Turns one function into proof obligations.

The function body is executed symbolically: variables hold Z3 terms, and at each point we
keep a list of facts known to be true. Wherever Python could fail, or a contract makes a
claim, we record an obligation "these facts imply this goal". `solve.py` checks them.

Two modes of evaluation share this code:
  * exec  - real Python. Partial operations (indexing, division...) create obligations.
  * ghost - specifications and proofs. Everything is total; nothing may have side effects.
"""
from __future__ import annotations

import ast
import contextlib
from dataclasses import dataclass, replace

import z3

from .frontend import *
from .smt import And, Implies, MultiPattern, World, pick_triggers, quantify
from .typesys import *

TRUE, FALSE = z3.BoolVal(True), z3.BoolVal(False)


@dataclass
class Place:
    """Where a value lives: a variable plus a path into it, e.g. grid[i].cells."""

    root: str
    steps: tuple = ()


@dataclass
class V:
    term: object  # None only for a bare [] / {} / set() whose type is not known yet
    ty: Ty
    place: Place | None = None


@dataclass
class Bind:
    v: V
    ghost: bool = False
    dead: str | None = None  # why the variable can no longer be used
    borrow: str | None = None  # root variable this one aliases (read-only)
    fixed: bool = False  # a `modifies` parameter: may be mutated, not replaced or given away


@dataclass
class State:
    env: dict
    facts: list
    alive: bool = True

    def fork(self, *extra):
        return State({k: replace(b) for k, b in self.env.items()}, [*self.facts, *extra], self.alive)


@dataclass
class Obligation:
    facts: list
    goal: object
    msg: str
    module: object
    node: object
    clause: tuple | None = None  # (module, node) of the contract clause being checked
    watch: list = None  # [(name, V)] to display in counterexamples
    nonlinear: bool = False
    known: list = None  # [(label, module, node)]: clauses that hold at this point, for error messages


@dataclass
class It:
    """An iteration space. For sequences `h` runs from h0 to hn; for sets/dicts it is unordered."""

    kind: str
    h0: object = None
    hn: object = None
    at: object = None  # h -> structure of V (a V, or a list of structures for tuples)
    trig: object = None  # h -> term that mentions the source element
    root: str | None = None
    keys: V | None = None  # kind == "set": the set of keys
    is_range: bool = False


def add(a, b):
    if z3.is_int_value(a) and a.as_long() == 0:
        return b
    if z3.is_int_value(b) and b.as_long() == 0:
        return a
    return a + b


def num(n):
    return z3.IntVal(n)


def int_literal(node):
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        v = int_literal(node.operand)
        return None if v is None else -v
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    return None


class Verifier:
    def __init__(self, fn: FuncInfo):
        self.fn = fn
        self.w = World(fn.module.classes)
        self.module = fn.module
        self.st = State({}, [])
        self.path: list = []
        self.binders = 0
        self.ghost = fn.mode != "exec"
        self.obs: list[Obligation] = []
        self.dry = 0
        self.writes: list[set] = []
        self.frames: list = []  # enclosing loops, try bodies, handlers and finally blocks
        self.comp_env = None  # inside a comprehension: the variables outside it
        self.catching = True
        self.locks: list = []
        self.allow_mut = None
        self.no_return = False
        self.contract = False
        self.var_types: dict = {}
        self.locals: set = set()
        self.entry: dict = {}
        self.measure = None
        self.tmap: dict = {}
        self.own = {t.name for t in getattr(fn.node, "type_params", [])}
        self.fuel: dict = {}
        self.fuel_base: dict = {}
        self.spec_decls: dict = {}
        self.suppress = fn.scc if fn.mode == "spec" else frozenset()
        self.pre_facts = None
        self.origin: dict = {}  # id of a fact -> (fact, label, module, node, values of its variables)
        self.hints: list = []  # (module, node, text), shown only if verification fails

    # ------------------------------------------------------------ plumbing
    def err(self, node, msg):
        e = Unsupported(node, msg)
        e.module = self.module
        raise e

    @contextlib.contextmanager
    def setting(self, **kw):
        old = {k: getattr(self, k) for k in kw}
        for k, v in kw.items():
            setattr(self, k, v)
        try:
            yield
        finally:
            for k, v in old.items():
                setattr(self, k, v)

    @contextlib.contextmanager
    def under(self, *conds):
        n = len(self.path)
        self.path.extend(c for c in conds if not z3.is_true(c))
        try:
            yield
        finally:
            del self.path[n:]

    @contextlib.contextmanager
    def scope(self, module, env, entry=None, tmap=None, own=frozenset(), contract=False):
        """Evaluate something written elsewhere (a contract, a spec body) in its own namespace."""
        saved = self.st.env
        self.st.env = env
        try:
            with self.setting(module=module, locals=set(), entry=entry or {}, tmap=tmap or {}, own=own, ghost=True, contract=contract):
                yield
        finally:
            self.st.env = saved

    def fresh(self, name, ty, node):
        if self.binders:
            self.err(node, "this expression is not allowed inside forall/exists/all/any, a comprehension, a sort key or a @spec function")
        return self.w.fresh(name, ty)

    def assume(self, fact):
        if self.binders:
            return
        self.st.facts.append(Implies(And(*self.path), fact))

    def oblige(self, goal, msg, node, clause=None, nonlinear=False, facts=None):
        if z3.is_true(goal):
            return
        if not self.dry:
            watch = [(n, b.v) for n, b in self.st.env.items() if b.v.term is not None and not b.dead]
            seen = {n for n, _ in watch}
            watch += [(n, b.v) for n, b in self.entry.items() if n not in seen]
            f = [*self.st.facts, *self.path] if facts is None else facts
            self.obs.append(Obligation(f, goal, msg, self.module, node, clause, watch, nonlinear, self.known(f, dict(watch))))
        self.assume(goal)

    def note(self, label, node, reads=None, skip=(), module=None):
        """Remember where the newest fact came from. `reads`: the code whose variables it is about."""
        if self.st.facts and not self.dry:
            f = self.st.facts[-1]
            names = {n.id for n in ast.walk(reads or node) if isinstance(n, ast.Name)} - set(skip)
            vals = {n: self.st.env[n].v.term for n in names if n in self.st.env and self.st.env[n].v.term is not None}
            self.origin[f.get_id()] = (f, label, module or self.module, node, vals)

    def known(self, facts, now):
        """The remembered facts that are still about the current values of the variables."""
        out = []
        for f in facts:
            o = self.origin.get(f.get_id())
            if o and all(n in now and now[n].term.eq(t) for n, t in o[4].items()):
                out.append(o[1:4])
        return out

    def need(self, goal, msg, node):
        """An obligation that only real execution has to meet."""
        if not self.ghost:
            self.oblige(goal, msg, node)

    # ------------------------------------------------------------ exceptions
    def fails(self, exc, bad, ok, msg, node):
        """An operation that Python performs iff `ok` or a subset of it: when `bad` holds it
        raises exactly `exc`. If that is caught, follow the exception; otherwise it must not happen.

        `bad` must be exact. Cases that are neither ok nor bad (such as xs[i] with a negative
        i, which works in Python but is not accepted here) stay forbidden in any case."""
        if self.ghost:
            return
        if self.raising(builtin_exception(exc), bad, node):
            self.oblige(z3.Implies(z3.Not(bad), ok), msg, node)
        else:
            self.oblige(ok, msg, node)

    def handled(self, exc):
        """Is `exc` certainly caught, or declared with raises(...)?"""
        if not self.catching:
            return False
        for f in self.frames:
            if f["kind"] == "try" and any(exc.under(h) for hs in f["handlers"] for h in hs):
                return True
        return any(exc.under(e) for e, _ in self.fn.raises)

    def raising(self, exc, cond, node, certain=True, effect=None):
        """Branch off a state in which `exc` is raised because of `cond`, and continue here
        without it. With certain=False, `cond` only makes the exception possible."""
        if not self.handled(exc):
            return False
        here = self.st
        self.st = here.fork(*self.path, cond)
        if self.comp_env is not None:
            self.st.env = {k: replace(b) for k, b in self.comp_env.items()}
        with self.setting(path=[], binders=0, comp_env=None):
            if effect:
                effect()
            self.jump("raise", exc, node)
        self.st = here
        if certain:
            self.assume(z3.Not(cond))
        return True

    def jump(self, kind, what, node):
        """Leave the current point by raise/return/break/continue, going outwards through
        the enclosing blocks until something stops it."""
        st, self.st = self.st, State({}, [], False)
        for f in reversed(self.frames):
            if f["kind"] == "handler" and f["name"] in st.env:
                st.env[f["name"]].dead = "Python deletes the exception variable at the end of its except block"
            elif f["kind"] == "finally":
                f["pending"].append((kind, what, node, st))
                return
            elif f["kind"] == "loop" and kind in ("break", "continue"):
                f[kind].append(st)
                return
            elif f["kind"] == "try" and kind == "raise":
                for i, hs in enumerate(f["handlers"]):
                    if any(what.under(h) for h in hs):
                        f["caught"].append((i, what, st))
                        return
                    if not what.exact:  # it may or may not be one of these subclasses
                        for h in hs:
                            if h.under(what):
                                f["caught"].append((i, replace(h, exact=False), st.fork()))
        self.st = st
        if kind == "return":
            self.do_return(what, node)
        else:
            self.escape(what, node)

    def escape(self, exc, node):
        """The exception leaves the function: allowed only as declared with raises(...)."""
        conds = []
        for e, c in self.fn.raises:
            if exc.under(e):
                with self.scope(self.fn.module, self.entry, None, self.tmap, self.own, True):
                    conds.append(self.cond(c))
        for p in self.fn.modifies:
            if not self.fn.init:  # an object whose __init__ failed is never seen by anyone
                self.keep_rules(p, self.st.env[p].v, node)
        self.oblige(z3.Or(*conds) if conds else FALSE,
                    f"{exc.short} may be raised here, outside the condition declared with raises(...)" if conds
                    else f"{exc.short} may be raised here; prove this is unreachable, catch it, or declare raises({exc.short}, condition)", node)
        self.st.alive = False

    # ------------------------------------------------------------ rules of classes
    def ruled(self, ty, seen=()):
        """Does a value of this type contain an object with a @rule?"""
        if isinstance(ty, ClassT):
            c = self.w.classes[ty.name]
            return bool(c.rules) or ty not in seen and any(self.ruled(t, (*seen, ty)) for _, t in c.fields)
        parts = ty.elems if isinstance(ty, TupleT) else ty.members if isinstance(ty, UnionT) else (ty.key, ty.val) if isinstance(ty, DictT) else (ty.elem,) if isinstance(ty, (ListT, SetT, DequeT, CounterT)) else ()
        return any(self.ruled(t, seen) for t in parts)

    def rules(self, ty, x, seen=()):
        """The @rule conditions of all objects inside the term x."""
        w = self.w
        if not self.ruled(ty):
            return TRUE
        if isinstance(ty, ClassT):
            c = w.classes[ty.name]
            if ty in seen:
                self.err(self.fn.node, f"{ty} contains itself, and @rule does not support that")
            own = [self.spec_app(m, [x], {}, set()) for m in c.rules]
            return And(*own, *[self.rules(t, w.field(ty, x, i), (*seen, ty)) for i, (_, t) in enumerate(c.fields)])
        if isinstance(ty, TupleT):
            return And(*[self.rules(t, w.field(ty, x, i), seen) for i, t in enumerate(ty.elems)])
        if isinstance(ty, UnionT):
            return And(*[Implies(w.is_member(ty, x, m), self.rules(m, w.project(ty, x, m), seen)) for m in ty.members])
        t = w.th(ty)
        if isinstance(ty, (ListT, DequeT)):
            i = self.raw("i", INT)
            return z3.ForAll([i], Implies(z3.And(0 <= i, i < t.len(x)), self.rules(ty.elem, t.idx(x, i), seen)), patterns=[t.idx(x, i)])
        k = self.raw("k", ty.key if isinstance(ty, (DictT, CounterT)) else ty.elem)
        inner = [self.rules(k_ty, k, seen) for k_ty in [ty.key if isinstance(ty, (DictT, CounterT)) else ty.elem]]
        if isinstance(ty, DictT):
            inner.append(self.rules(ty.val, t.get(x, k), seen))
            return z3.ForAll([k], Implies(t.has(x, k), And(*inner)), patterns=[t.has(x, k), t.get(x, k)])
        return z3.ForAll([k], Implies(t.has(x, k), And(*inner)), patterns=[t.has(x, k)])

    def know_rules(self, name, v, ty=None):
        """Assume the rules for a value that comes from outside."""
        if self.ruled(ty or v.ty):
            with self.in_ghost():
                self.assume(self.rules(ty or v.ty, v.term))
            self.note(f"@rule of {ty or v.ty} for", ast.copy_location(ast.Name(name, ast.Load()), self.fn.node))

    def keep_rules(self, name, v, node, what=None):
        """Prove them for a value that goes to someone else."""
        if self.ruled(v.ty):
            with self.in_ghost():
                g = self.rules(v.ty, v.term)
            self.oblige(g, what or f"the @rule of {v.ty} may not hold for {name} here", node)

    def st_Try(self, s):
        if self.ghost:
            self.err(s, "try is not available in specifications and proofs")
        for n in (x for b in s.finalbody for x in ast.walk(b)):
            if isinstance(n, (ast.Return, ast.Break, ast.Continue)):
                self.err(n, "return, break and continue inside `finally` are not supported (they silently discard exceptions)")
        handlers = []
        for h in s.handlers:
            ts = [ast.copy_location(ast.Name("BaseException", ast.Load()), h)] if h.type is None else h.type.elts if isinstance(h.type, ast.Tuple) else [h.type]
            es = [self.module.exception(t.id) if isinstance(t, ast.Name) and t.id not in self.locals else None for t in ts]
            if None in es:
                self.err(ts[es.index(None)], "this is not an exception class pyverus knows (a built-in one, or a class with only `pass` that inherits from one)")
            handlers.append(es)
        base, n = self.st, len(self.frames)
        self.st = base.fork()
        try:
            fin = {"kind": "finally", "pending": []}
            if s.finalbody:
                self.frames.append(fin)
            body = {"kind": "try", "handlers": handlers, "caught": []}
            self.frames.append(body)
            self.block(s.body)
            self.frames.pop()
            self.block(s.orelse)
            outs = [self.st]
            groups: dict = {}
            for i, exc, st in body["caught"]:
                groups.setdefault((i, exc), []).append(st)
            for (i, exc), sts in groups.items():
                h = s.handlers[i]
                self.st = self.join(base.facts, sts)
                self.frames.append({"kind": "handler", "name": h.name, "exc": exc})
                if h.name:
                    ty = VarT("exception")
                    self.bind_name(h.name, V(self.fresh(h.name, ty, h), ty), h)
                self.block(h.body)
                self.frames.pop()
                if h.name and h.name in self.st.env:
                    self.st.env[h.name].dead = "Python deletes the exception variable at the end of its except block"
                outs.append(self.st)
            self.st = self.join(base.facts, outs)
            if s.finalbody:
                self.frames.pop()
                self.block(s.finalbody)
                normal = self.st
                for kind, what, node, st in fin["pending"]:
                    self.st = st
                    self.block(s.finalbody)
                    if self.st.alive:
                        self.jump(kind, what, node)
                self.st = normal
        finally:
            del self.frames[n:]

    def mutable(self, ty):
        return self.module.is_mutable(ty)

    def type_of(self, node):
        t = self.module.type_of(node, self.own)
        self.module.check_type(t, node)
        return subst(t, self.tmap)

    # ------------------------------------------------------------ places and ownership
    def bind_of(self, name, node):
        b = self.st.env.get(name)
        if b is None:
            self.err(node, f"`{name}` may be used before it is assigned")
        if b.dead:
            self.err(node, f"`{name}` cannot be used here: {b.dead}")
        return b

    def write(self, name):
        for w in self.writes:
            w.add(name)

    def kill_borrows(self, root, why):
        for n, b in self.st.env.items():
            if b.borrow == root and not b.dead:
                b.dead = why
                self.write(n)

    def ssa(self, term, ty, name):
        """Give compound container terms a name; this keeps quantifier triggers small."""
        if self.binders or not isinstance(ty, (ListT, SetT, DictT, DequeT, CounterT)) or z3.is_const(term):
            return term
        c = self.w.fresh(name, ty)
        self.assume(c == term)
        return c

    def mutate(self, place, term, node):
        """Write `term` to an existing location in place."""
        if self.ghost:
            self.err(node, "specification and proof code cannot modify values")
        b = self.bind_of(place.root, node)
        if b.ghost:
            self.err(node, f"`{place.root}` is a ghost variable")
        if b.borrow == "<caller>" and place.root not in dict(self.fn.params):
            self.err(node, f"`{place.root}` is a read-only alias of an argument, which belongs to the caller; work on a copy")
        if b.borrow == "<caller>":
            self.err(node, f"`{place.root}` belongs to the caller; declare `modifies({place.root})` at the top of the function to change it")
        if b.borrow:
            self.err(node, f"`{place.root}` is a read-only alias of something inside `{b.borrow}`; modify that directly, or work on a copy")
        if place.root in self.locks:
            self.err(node, f"`{place.root}` is being iterated over, so it cannot be modified inside the loop")
        b.v = V(self.ssa(self._rebuild(b.v, place.steps, term, node), b.v.ty, place.root), b.v.ty)
        self.write(place.root)
        self.kill_borrows(place.root, f"it aliases part of `{place.root}`, which was modified on line {node.lineno}")

    def _rebuild(self, v, steps, new, node):
        if not steps:
            return new
        (kind, k), rest = steps[0], steps[1:]
        inner = self._rebuild(self._step(v, steps[0]), rest, new, node)
        if kind == "idx":
            return self.w.th(v.ty).upd(v.term, k, inner)
        if kind == "key":
            return self.w.th(v.ty).upd(v.term, k, inner)
        if kind == "field":
            return self.w.set_field(v.ty, v.term, k, inner)
        return self.w.inject(v.ty, k, inner)

    def _step(self, v, step):
        kind, k = step
        place = v.place and Place(v.place.root, (*v.place.steps, step))
        if kind == "idx":
            return V(self.w.th(v.ty).idx(v.term, k), v.ty.elem, place)
        if kind == "key":
            return V(self.w.th(v.ty).get(v.term, k), v.ty.val, place)
        if kind == "field":
            t = v.ty.elems[k] if isinstance(v.ty, TupleT) else self.w.classes[v.ty.name].fields[k][1]
            return V(self.w.field(v.ty, v.term, k), t, place)
        return V(self.w.project(v.ty, v.term, k), k, place)

    def consume(self, v, node):
        """v gets a new owner (stored in a container, returned...). Two owners would be an alias."""
        if self.ghost or not self.mutable(v.ty) or v.place is None:
            return V(v.term, v.ty)
        name = v.place.root
        b = self.bind_of(name, node)
        if v.place.steps:
            self.err(node, f"this would make a second reference to a mutable {v.ty} inside `{name}`; store a copy instead")
        if b.borrow or b.fixed:
            whose = "the caller" if b.fixed or b.borrow == "<caller>" else f"`{b.borrow}`"
            self.err(node, f"`{name}` is a mutable {v.ty} that belongs to {whose}, so this would create an alias; use a copy, e.g. {name}.copy()")
        if name in self.locks:
            self.err(node, f"`{name}` is being iterated over, so it cannot be given away inside the loop")
        why = f"it was handed over on line {node.lineno} (two names for one mutable object are not allowed; make a copy if you need both)"
        b.dead = why
        self.write(name)
        self.kill_borrows(name, why)
        return V(v.term, v.ty)

    # ------------------------------------------------------------ conversions
    def coerce(self, v: V, ty: Ty, node) -> V:
        if v.ty == ty:
            return v
        w = self.w
        if v.term is None:
            for t in ty.members if isinstance(ty, UnionT) else (ty,):
                if type(t) is type(v.ty):
                    return self.coerce(V(w.th(t).empty, t), ty, node)
        elif v.ty == BOOL and ty == INT:
            return V(z3.If(v.term, num(1), num(0)), INT)
        elif isinstance(ty, UnionT) and not isinstance(v.ty, UnionT):
            m = v.ty if v.ty in ty.members else INT if v.ty == BOOL and INT in ty.members else None
            if m is not None:
                return V(w.inject(ty, m, self.coerce(v, m, node).term), ty, v.place)
        elif isinstance(v.ty, UnionT):
            targets = ty.members if isinstance(ty, UnionT) else (ty,)
            common = [m for m in v.ty.members if m in targets]
            if common:
                self.need(z3.Or(*[w.is_member(v.ty, v.term, m) for m in common]) if len(common) < len(v.ty.members) else TRUE,
                          f"the value may not be a {ty} here (it has type {v.ty})", node)
                if not isinstance(ty, UnionT):
                    return self._step(v, ("proj", ty))
                term = None
                for m in reversed(common):
                    t = w.inject(ty, m, w.project(v.ty, v.term, m))
                    term = t if term is None else z3.If(w.is_member(v.ty, v.term, m), t, term)
                return V(term, ty, v.place)
        elif isinstance(v.ty, TupleT) and isinstance(ty, TupleT) and len(v.ty.elems) == len(ty.elems):
            parts = [self.coerce(self._step(v, ("field", i)), t, node) for i, t in enumerate(ty.elems)]
            return V(w.make(ty, [p.term for p in parts]), ty, v.place)
        self.err(node, f"expected {ty}, found {v.ty}")

    def join_types(self, a, b, node):
        if a == b:
            return a
        if {a, b} == {INT, BOOL}:
            return INT
        if has_unknown(a) and type(a) is type(b):
            return b
        if has_unknown(b) and type(a) is type(b):
            return a
        for x, y in ((a, b), (b, a)):
            if isinstance(x, UnionT) and (y in x.members or y == BOOL and INT in x.members or has_unknown(y)):
                return x
        if isinstance(a, (UnionT, ClassT)) or isinstance(b, (UnionT, ClassT)) or NONE in (a, b):
            try:
                return make_union([a, b])
            except ValueError:
                pass
        self.err(node, f"incompatible types {a} and {b}")

    def truth(self, v, node):
        w = self.w
        if v.ty == BOOL:
            return v.term
        if v.ty == INT:
            return v.term != 0
        if v.ty == NONE or v.term is None:
            return FALSE
        if v.ty == STR or isinstance(v.ty, (ListT, SetT, DictT, DequeT, CounterT)):
            return w.th(v.ty).len(v.term) != 0
        if isinstance(v.ty, ClassT):
            if "__len__" in w.classes[v.ty.name].methods:
                self.err(node, f"{v.ty} has a __len__, so Python uses that to decide; write len(...) > 0")
            return TRUE
        if isinstance(v.ty, TupleT):
            return z3.BoolVal(bool(v.ty.elems))
        if isinstance(v.ty, UnionT):
            return z3.Or(*[And(w.is_member(v.ty, v.term, m), self.truth(V(w.project(v.ty, v.term, m), m), node)) for m in v.ty.members])
        self.err(node, f"cannot use a value of type {v.ty} as a condition")

    # ------------------------------------------------------------ expressions
    def ev(self, node, want: Ty | None = None) -> V:
        f = getattr(self, "ev_" + type(node).__name__, None)
        if f is None:
            self.err(node, f"unsupported expression: {type(node).__name__}")
        return f(node, want)

    def ev_as(self, node, ty) -> V:
        return self.coerce(self.ev(node, ty), ty, node)

    def cond(self, node):
        if isinstance(node, ast.BoolOp):  # only the truth of the operands matters here, not their type
            out, known = [], []
            for x in node.values:
                with self.under(*known):
                    c = self.cond(x)
                out.append(c)
                known.append(c if isinstance(node.op, ast.And) else z3.Not(c))
            return z3.And(*out) if isinstance(node.op, ast.And) else z3.Or(*out)
        return self.truth(self.ev(node), node)

    def in_ghost(self):
        return self.setting(ghost=True)

    def ev_Constant(self, n, want):
        c = n.value
        if c is None:
            return V(self.w.make(NONE, []), NONE)
        if isinstance(c, bool):
            return V(z3.BoolVal(c), BOOL)
        if isinstance(c, int):
            return V(num(c), INT)
        if isinstance(c, str):
            return V(self.w.str_lit(c), STR)
        self.err(n, f"unsupported constant of type {type(c).__name__}")

    def ev_JoinedStr(self, n, want):
        self.in_exec_only(n, "f-strings")
        for p in n.values:
            if isinstance(p, ast.FormattedValue):
                if p.format_spec:
                    self.err(p, "format specifications in f-strings are not supported")
                self.ev(p.value)
        return V(self.fresh("fstring", STR, n), STR)

    def in_exec_only(self, n, what):
        if self.ghost:
            self.err(n, f"{what} are not available in specifications and proofs")

    def ev_Name(self, n, want):
        if n.id in self.st.env or n.id in self.locals:
            b = self.bind_of(n.id, n)
            if b.ghost and not self.ghost:
                self.err(n, f"`{n.id}` is a ghost variable; it does not exist when the program runs")
            return V(b.v.term, b.v.ty, Place(n.id))
        c = self.module.lookup(n.id)
        if isinstance(c, Alias) and not c.module._looks_like_type(c.node):
            c = Const(c.node, c.module)
        if isinstance(c, Const):
            with self.scope(c.module, {}):
                v = self.ev(c.node)
            if self.mutable(v.ty):
                self.err(n, "module-level mutable values are not supported")
            return V(v.term, v.ty)
        if isinstance(c, Opaque):
            self.err(n, f"cannot use `{n.id}`: {c.why}")
        self.err(n, f"unknown name `{n.id}`" if c is None else f"`{n.id}` can only be called")

    def ev_Tuple(self, n, want):
        ws = want.elems if isinstance(want, TupleT) and len(want.elems) == len(n.elts) else [None] * len(n.elts)
        vs = [self.ev(e, t) if t is None else self.ev_as(e, t) for e, t in zip(n.elts, ws)]
        for v, e in zip(vs, n.elts):
            if v.term is None:
                self.err(e, "the type of this empty container is not known; assign it to an annotated variable first")
        vs = [self.consume(v, e) for v, e in zip(vs, n.elts)]
        ty = TupleT(tuple(v.ty for v in vs))
        return V(self.w.make(ty, [v.term for v in vs]), ty)

    def elements(self, elts, want_elem):
        vs = [self.ev(e, want_elem) for e in elts]
        ty = want_elem
        if ty is None or has_unknown(ty):
            ty = vs[0].ty
            for v, e in zip(vs[1:], elts[1:]):
                ty = self.join_types(ty, v.ty, e)
        if has_unknown(ty):
            self.err(elts[0], "cannot tell the element type; assign to an annotated variable first")
        return ty, [self.consume(self.coerce(v, ty, e), e).term for v, e in zip(vs, elts)]

    def _want(self, want, cls):
        if isinstance(want, UnionT):
            want = next((m for m in want.members if isinstance(m, cls)), None)
        return want if isinstance(want, cls) and not has_unknown(want) else None

    def ev_List(self, n, want):
        want = self._want(want, ListT)
        if not n.elts:
            return V(self.w.th(want).empty, want) if want else V(None, ListT(UNKNOWN))
        if any(isinstance(e, ast.Starred) for e in n.elts):
            self.err(n, "`*` inside a list is not supported")
        ety, terms = self.elements(n.elts, want.elem if want else None)
        t = self.w.th(ListT(ety))
        r = t.empty
        for x in terms:
            r = t.push(r, x)
        return V(r, t.ty)

    def ev_Set(self, n, want):
        want = self._want(want, SetT)
        ety, terms = self.elements(n.elts, want.elem if want else None)
        self.module.check_type(SetT(ety), n)
        t = self.w.th(SetT(ety))
        r = t.empty
        for x in terms:
            r = t.add(r, x)
        return V(r, t.ty)

    def ev_Dict(self, n, want):
        want = self._want(want, DictT)
        if not n.keys:
            return V(self.w.th(want).empty, want) if want else V(None, DictT(UNKNOWN, UNKNOWN))
        if None in n.keys:
            self.err(n, "`**` inside a dict is not supported")
        kty, ks = self.elements(n.keys, want.key if want else None)
        vty, vs = self.elements(n.values, want.val if want else None)
        self.module.check_type(DictT(kty, vty), n)
        t = self.w.th(DictT(kty, vty))
        r = t.empty
        for k, v in zip(ks, vs):
            r = t.upd(r, k, v)
        return V(r, t.ty)

    def ev_UnaryOp(self, n, want):
        if isinstance(n.op, ast.Not):
            return V(z3.Not(self.cond(n.operand)), BOOL)
        lit = int_literal(n)
        if lit is not None:
            return V(num(lit), INT)
        v = self.ev_as(n.operand, INT)
        if isinstance(n.op, ast.USub):
            return V(-v.term, INT)
        if isinstance(n.op, ast.UAdd):
            return V(v.term, INT)
        return V(-v.term - 1, INT)  # ~x

    def ev_BoolOp(self, n, want):
        """Short-circuiting: later operands are evaluated knowing the earlier ones' outcome."""
        is_and = isinstance(n.op, ast.And)
        out, known = [], []
        for x in n.values:
            with self.under(*known):
                v = self.ev(x)
                if v.ty != BOOL:
                    self.err(x, f"operands of and/or must be bool here, found {v.ty}; write an explicit comparison")
            out.append(v.term)
            known.append(v.term if is_and else z3.Not(v.term))
        return V(z3.And(*out) if is_and else z3.Or(*out), BOOL)

    def ev_IfExp(self, n, want):
        c = self.cond(n.test)
        with self.under(c):
            a = self.ev(n.body, want)
        with self.under(z3.Not(c)):
            b = self.ev(n.orelse, want)
        ty = want if want is not None and not has_unknown(want) else self.join_types(a.ty, b.ty, n)
        for v, e in ((a, n.body), (b, n.orelse)):
            if not self.ghost and v.place and self.mutable(v.ty):
                self.err(e, "a conditional expression cannot choose between mutable objects; use an if statement")
        with self.under(c):
            a = self.coerce(a, ty, n.body)
        with self.under(z3.Not(c)):
            b = self.coerce(b, ty, n.orelse)
        if a.term is None:
            return a
        return V(z3.If(c, a.term, b.term), ty)

    # -- arithmetic
    def ev_BinOp(self, n, want):
        a = self.ev(n.left, want if isinstance(n.op, (ast.Add, ast.BitOr, ast.Mult)) else None)
        b = self.ev(n.right, a.ty if isinstance(a.ty, (ListT, SetT)) and not has_unknown(a.ty) else None)
        return self.binop(n.op, a, b, n, n.right)

    def binop(self, op, a, b, n, rnode=None):
        w = self.w
        seqish = lambda v: v.ty == STR or isinstance(v.ty, ListT)
        if isinstance(op, ast.Add) and seqish(a) and seqish(b):
            ty = self.join_types(a.ty, b.ty, n)
            if has_unknown(ty):
                return a
            if ty != STR and self.mutable(ty.elem) and not self.ghost:
                self.err(n, f"joining lists of mutable {ty.elem} would create aliases of the elements")
            a, b, t = self.coerce(a, ty, n), self.coerce(b, ty, n), w.th(ty)
            if a.term.eq(t.empty):
                return V(b.term, ty)
            if z3.is_app(b.term) and b.term.decl().eq(t.push) and b.term.arg(0).eq(t.empty):
                return V(t.push(a.term, b.term.arg(1)), ty)  # xs + [x]
            return V(t.cat(a.term, b.term), ty)
        if isinstance(op, ast.Mult) and (seqish(a) or seqish(b)):
            if not seqish(a):
                a, b = b, a
            t, k = w.th(a.ty), self.coerce(b, INT, n).term
            if a.ty != STR and self.mutable(a.ty.elem) and not self.ghost:
                self.err(n, f"[...] * n repeats the *same* mutable {a.ty.elem} n times; use a list comprehension")
            if z3.is_app(a.term) and a.term.decl().eq(t.push) and a.term.arg(0).eq(t.empty):
                return V(t.repeat(a.term.arg(1), k), a.ty)
            self.err(n, "only a one-element list or string can be repeated")
        if isinstance(a.ty, SetT) and isinstance(b.ty, SetT):
            ty = self.join_types(a.ty, b.ty, n)
            f = {ast.BitOr: "union", ast.BitAnd: "inter", ast.Sub: "diff"}.get(type(op))
            if f and not has_unknown(ty):
                return V(getattr(w.th(ty), f)(self.coerce(a, ty, n).term, self.coerce(b, ty, n).term), ty)
        x, y = self.coerce(a, INT, n).term, self.coerce(b, INT, n).term
        if isinstance(op, ast.Add):
            return V(x + y, INT)
        if isinstance(op, ast.Sub):
            return V(x - y, INT)
        if isinstance(op, ast.Mult):
            return V(x * y, INT)
        if isinstance(op, (ast.FloorDiv, ast.Mod)):
            self.fails("ZeroDivisionError", y == 0, y != 0, "possible division by zero", n)
            return V(self.divmod(x, y, isinstance(op, ast.Mod)), INT)
        lit = y.as_long() if z3.is_int_value(y) else None
        if isinstance(op, (ast.LShift, ast.RShift)) and lit is not None and 0 <= lit <= 4096:
            return V(x * num(2**lit) if isinstance(op, ast.LShift) else x / num(2**lit), INT)
        if isinstance(op, ast.Pow) and lit is not None and 0 <= lit <= 16:
            if z3.is_int_value(x):
                return V(num(x.as_long() ** lit), INT)
            r = num(1)
            for i in range(lit):
                r = x if i == 0 else r * x
            return V(r, INT)
        hint = {
            ast.Div: "`/` produces a float, and floats are not supported; use `//`",
            ast.Pow: "`**` needs a constant exponent from 0 to 16",
            ast.LShift: "shifts need a constant amount", ast.RShift: "shifts need a constant amount",
        }.get(type(op), "bitwise operations on integers are not supported")  # fmt: skip
        self.err(n, hint)

    @staticmethod
    def divmod(x, y, mod):
        """Python rounds towards minus infinity; Z3 keeps the remainder non-negative."""
        if z3.is_int_value(y) and y.as_long() > 0:
            return x % y if mod else x / y
        if mod:
            return z3.If(y > 0, x % y, -((-x) % (-y)))
        return z3.If(y > 0, x / y, (-x) / (-y))

    # -- comparisons
    def ev_Compare(self, n, want):
        left, out = self.ev(n.left), []
        lnode = n.left
        for op, rn in zip(n.ops, n.comparators):
            with self.under(*out):
                if isinstance(op, (ast.In, ast.NotIn)):
                    c = self.contains(left, rn, n)
                    right = None
                else:
                    right = self.ev(rn, left.ty if not has_unknown(left.ty) else None)
                    c = self.compare(op, left, right, n)
            out.append(z3.Not(c) if isinstance(op, (ast.NotEq, ast.NotIn, ast.IsNot)) else c)
            if right is None and len(n.ops) > 1:
                self.err(n, "`in` cannot be part of a chained comparison")
            left, lnode = right, rn
        return V(And(*out) if len(out) > 1 else out[0], BOOL)

    def compare(self, op, a, b, n):
        w = self.w
        if isinstance(op, (ast.Is, ast.IsNot)):
            if NONE not in (a.ty, b.ty):
                self.err(n, "`is` is only supported for comparing with None")
            op = ast.Eq()
        if isinstance(op, (ast.Eq, ast.NotEq)):
            if a.term is None and b.term is None:
                return TRUE
            if NONE in (a.ty, b.ty):
                o = b if a.ty == NONE else a
                if o.ty == NONE:
                    return TRUE
                return w.is_member(o.ty, o.term, NONE) if isinstance(o.ty, UnionT) and NONE in o.ty.members else FALSE
            ty = self.join_types(a.ty, b.ty, n)
            self.comparable(ty, n)
            return w.eq(ty, self.coerce(a, ty, n).term, self.coerce(b, ty, n).term)
        if isinstance(a.ty, SetT) and a.ty == b.ty:
            x, y, t = a.term, b.term, w.th(a.ty)
            if isinstance(op, ast.LtE):
                return t.sub(x, y)
            if isinstance(op, ast.GtE):
                return t.sub(y, x)
        if a.ty == b.ty and a.ty not in (INT, BOOL) and w.orderable(a.ty):  # strings and tuples
            x, y = (a.term, b.term) if isinstance(op, (ast.Lt, ast.GtE)) else (b.term, a.term)
            lt = w.less(a.ty, x, y)  # <= is "not >"
            return z3.Not(lt) if isinstance(op, (ast.LtE, ast.GtE)) else lt
        for v in (a, b):
            if v.ty not in (INT, BOOL) and not isinstance(v.ty, UnionT):
                self.err(n, f"ordering comparisons are not supported for {v.ty}")
        x, y = self.coerce(a, INT, n).term, self.coerce(b, INT, n).term
        return {ast.Lt: x < y, ast.LtE: x <= y, ast.Gt: x > y, ast.GtE: x >= y}[type(op)]

    def comparable(self, ty, node, seen=()):
        """Is Python's == on this type the same as being equal in logic?"""
        if isinstance(ty, CounterT):
            self.err(node, "Counter objects cannot be compared here (Python ignores counts of zero); compare the counts you need")
        if isinstance(ty, ClassT) and ty not in seen:
            c = self.w.classes[ty.name]
            if c.plain and not self.ghost:
                self.err(node, f"== on {ty} objects asks whether they are the same object, because {ty} is not a dataclass; compare their fields")
            for _, t in c.fields:
                self.comparable(t, node, (*seen, ty))
        for t in ty.elems if isinstance(ty, TupleT) else ty.members if isinstance(ty, UnionT) else (ty.key, ty.val) if isinstance(ty, DictT) else (ty.elem,) if isinstance(ty, (ListT, SetT, DequeT)) else ():
            self.comparable(t, node, seen)

    def contains(self, x, cnode, n):
        w = self.w
        if isinstance(cnode, ast.Call) and isinstance(cnode.func, ast.Attribute) and cnode.func.attr in ("keys", "values", "items") and not cnode.args:
            d = self.unwrap(self.ev(cnode.func.value), cnode, (DictT, CounterT))
            if isinstance(d.ty, (DictT, CounterT)):
                t, view = w.th(d.ty), cnode.func.attr
                if view == "keys":
                    return t.has(d.term, self.coerce(x, d.ty.key, n).term)
                self.comparable(d.ty.val, n)
                if view == "items":
                    p = self.coerce(x, TupleT((d.ty.key, d.ty.val)), n)
                    k = w.field(p.ty, p.term, 0)
                    return z3.And(t.has(d.term, k), w.eq(d.ty.val, t.get(d.term, k), w.field(p.ty, p.term, 1)))
                k, val = self.raw("k", d.ty.key), self.coerce(x, d.ty.val, n).term
                return quantify(False, [k], z3.And(t.has(d.term, k), w.eq(d.ty.val, t.get(d.term, k), val)), [t.has(d.term, k), t.get(d.term, k)])
        if self.is_builtin_call(cnode, "py:range"):
            it = self.iterate(cnode)
            if not it.is_range:
                self.err(cnode, "`in range(...)` needs step 1")
            v = self.coerce(x, INT, n).term
            return z3.And(it.h0 <= v, v < it.hn)
        c = self.ev(cnode)
        if c.term is None:
            return FALSE
        if isinstance(c.ty, ClassT):
            m = w.classes[c.ty.name].methods.get("__contains__")
            if not isinstance(m, FuncInfo):
                self.err(n, f"`in` needs a method __contains__ with @verify in {c.ty}")
            if m.ret != BOOL or len(m.params) != 2:
                self.err(n, "__contains__ has to take one argument and return bool")
            call = ast.copy_location(ast.Call(ast.copy_location(ast.Attribute(cnode, "__contains__", ast.Load()), n), [n.left], []), n)
            return self.user_call(m, c, call, None).term
        if c.ty == STR:
            s, t, sub = c.term, w.th(STR), self.coerce(x, STR, n).term
            ch = w.as_char(sub)
            if ch is not None:
                return t.has(s, ch)
            k = z3.Int("k")
            m = t.len(sub)
            return quantify(False, [k], z3.And(0 <= k, k + m <= t.len(s), t.ext_eq(t.slice(s, k, k + m), sub)), [t.slice(s, k, k + m)])
        if isinstance(c.ty, TupleT):
            return z3.Or(*[self.compare(ast.Eq(), x, self._step(c, ("field", i)), n) for i in range(len(c.ty.elems))])
        if isinstance(c.ty, (ListT, SetT, DictT, DequeT, CounterT)):
            kt = c.ty.key if isinstance(c.ty, DictT) else c.ty.elem
            self.comparable(kt, n)
            return w.th(c.ty).has(c.term, self.coerce(x, kt, n).term)
        self.err(n, f"`in` is not supported for {c.ty}")

    # -- access
    def index(self, v, node):
        """Index term for v[node]. Only a literal like -1 may count from the end."""
        lit = int_literal(node)
        n = self.w.th(v.ty).len(v.term)
        return n + num(lit) if lit is not None and lit < 0 else self.ev_as(node, INT).term

    def in_range(self, i, ln, node, msg, at, small=False):
        """Obligation for an index computed by self.index. small: huge indices raise OverflowError."""
        lit = int_literal(node)
        bad = i < 0 if lit is not None and lit < 0 else z3.Or(i >= ln, i < -ln)
        if small and lit is None:
            bad = z3.And(bad, -(2**63) <= i, i < 2**63)
        self.fails("IndexError", bad, z3.And(0 <= i, i < ln), msg, at)

    def ev_Subscript(self, n, want):
        v = self.unwrap(self.ev(n.value), n, (ListT, DictT, DequeT, CounterT, TupleT, Prim))
        w = self.w
        if isinstance(v.ty, CounterT):
            t, k = w.th(v.ty), self.ev_as(n.slice, v.ty.elem).term
            return V(z3.If(t.has(v.term, k), t.get(v.term, k), num(0)), INT)
        if isinstance(v.ty, DequeT):
            if isinstance(n.slice, ast.Slice):
                self.err(n, "a deque has no slices; use list(...) first")
            i = self.index(v, n.slice)
            self.in_range(i, w.th(v.ty).len(v.term), n.slice, "index may be out of range (pyverus requires 0 <= index < len)", n)
            return self._step(v, ("idx", i))
        if isinstance(v.ty, TupleT):
            i = int_literal(n.slice)
            if i is None or not -len(v.ty.elems) <= i < len(v.ty.elems):
                self.err(n, "a tuple index must be a constant within range")
            return self._step(v, ("field", i % len(v.ty.elems)))
        if isinstance(v.ty, DictT):
            k = self.ev_as(n.slice, v.ty.key).term
            has = w.th(v.ty).has(v.term, k)
            self.fails("KeyError", z3.Not(has), has, "the key may not be in the dict", n)
            return self._step(v, ("key", k))
        if v.term is None or not (v.ty == STR or isinstance(v.ty, ListT)):
            self.err(n, f"cannot index a value of type {v.ty}")
        t = w.th(v.ty)
        ln = t.len(v.term)
        if isinstance(n.slice, ast.Slice):
            s = n.slice
            if s.step is not None and (int_literal(s.step) != -1 or s.lower or s.upper):
                self.err(n, "slices with a step are not supported, except [::-1]")
            if v.ty != STR and self.mutable(v.ty.elem) and not self.ghost:
                self.err(n, f"slicing a list of mutable {v.ty.elem} would create aliases of the elements")
            if s.step is not None:
                return V(w.reverse(v.ty)(v.term), v.ty)
            lo = num(0) if s.lower is None else self.index(v, s.lower)
            hi = ln if s.upper is None else self.index(v, s.upper)
            for bound, term in ((s.lower, lo), (s.upper, hi)):
                if bound is not None and int_literal(bound) is None:
                    self.need(0 <= term, "this slice bound may be negative, and Python would then count from the end", bound)
            return V(t.slice(v.term, lo, hi), v.ty)
        i = self.index(v, n.slice)
        self.in_range(i, ln, n.slice, "index may be out of range (pyverus requires 0 <= index < len)", n)
        if v.ty == STR:
            return V(w.char(t.idx(v.term, i)), STR)
        return self._step(v, ("idx", i))

    def unwrap(self, v, n, kinds):
        """If v is a union with exactly one member of the wanted kinds, go to that member."""
        if isinstance(v.ty, UnionT):
            ms = [m for m in v.ty.members if isinstance(m, kinds) and m not in (NONE, INT, BOOL)]
            if len(ms) == 1:
                return self.coerce(v, ms[0], n)
        return v

    def ev_Attribute(self, n, want):
        v = self.ev(n.value)
        cls = self.w.classes
        idx = lambda t: next((i for i, (f, _) in enumerate(cls[t.name].fields) if f == n.attr), None)
        if isinstance(v.ty, UnionT):
            ms = [m for m in v.ty.members if isinstance(m, ClassT) and idx(m) is not None]
            if not ms:
                self.err(n, f"no member of {v.ty} has a field `{n.attr}`")
            if len(ms) > 1:
                w = self.w
                tys = {cls[m.name].fields[idx(m)][1] for m in ms}
                if len(tys) > 1:
                    self.err(n, f"`{n.attr}` has different types in {v.ty}; use match or isinstance on separate variables")
                self.need(z3.Or(*[w.is_member(v.ty, v.term, m) for m in ms]), f"the value may have no field `{n.attr}`", n)
                r = None
                for m in ms:
                    t = w.field(m, w.project(v.ty, v.term, m), idx(m))
                    r = t if r is None else z3.If(w.is_member(v.ty, v.term, m), t, r)
                ty = tys.pop()
                if self.mutable(ty) and not self.ghost:
                    self.err(n, "narrow the union with match before using a mutable field")
                return V(r, ty)
            v = self.coerce(v, ms[0], n)
        if isinstance(v.ty, ClassT) and idx(v.ty) is None:
            m = cls[v.ty.name].methods.get(n.attr)
            if isinstance(m, FuncInfo) and m.prop:
                return self.user_call(m, v, ast.copy_location(ast.Call(n, [], []), n), want)
            if m is not None:
                self.err(n, f"`{n.attr}` is a method of {v.ty}, so it needs parentheses" if isinstance(m, FuncInfo) else f"cannot use {v.ty}.{n.attr}: {m.why}")
        if not isinstance(v.ty, ClassT) or idx(v.ty) is None:
            self.err(n, f"{v.ty} has no field `{n.attr}`")
        return self._step(v, ("field", idx(v.ty)))

    # -- quantifiers and comprehensions
    def params_of_lambda(self, lam, types=None):
        if not isinstance(lam, ast.Lambda):
            self.err(lam, "expected a lambda, e.g. forall(lambda i: ...)")
        a = lam.args
        if a.vararg or a.kwarg or a.kwonlyargs or a.defaults or a.posonlyargs:
            self.err(lam, "only simple lambda parameters are supported")
        return [(p.arg, (types or {}).get(p.arg, INT)) for p in a.args]

    @contextlib.contextmanager
    def bound(self, names_vs):
        """Temporarily bind names to values (quantified variables, contract results...)."""
        saved, outer = dict(self.st.env), self.comp_env
        if outer is None:
            self.comp_env = saved
        for n, v in names_vs:
            shared = v.place and self.mutable(v.ty) and not self.ghost
            self.st.env[n] = Bind(v, ghost=self.ghost, borrow=v.place.root if shared else None)
        self.binders += 1
        try:
            yield
        finally:
            self.binders -= 1
            self.st.env, self.comp_env = saved, outer

    def raw(self, name, ty):
        return self.w.fresh(name, ty)

    def guess_types(self, lam):
        """Types of the lambda's parameters, as far as their use gives them away: `k in d`, `d[k]`,
        `xs.count(k)`, `k == "a"`, or an argument of a function. The default is int."""
        if not isinstance(lam, ast.Lambda):
            return {}
        names, found = {a.arg for a in lam.args.args}, {}

        def ty(e):
            if any(isinstance(x, ast.Name) and x.id in names for x in ast.walk(e)):
                return None
            saved = self.st
            self.st = self.st.fork()
            try:
                with self.setting(dry=self.dry + 1, catching=False, ghost=True):
                    return self.ev(e).ty
            except Unsupported:
                return None
            finally:
                self.st = saved

        def see(e, t):
            if isinstance(e, ast.Name) and e.id in names and t is not None and not has_unknown(t):
                found.setdefault(e.id, t)

        inside = lambda t: t.key if isinstance(t, (DictT, CounterT)) else t.elem if isinstance(t, (ListT, SetT, DequeT)) else STR if t == STR else None
        for x in ast.walk(lam.body):
            if isinstance(x, ast.Compare):
                for a, op, b in zip([x.left, *x.comparators], x.ops, x.comparators):
                    if isinstance(op, (ast.In, ast.NotIn)):
                        see(a, inside(ty(b)))
                    elif isinstance(a, ast.Name) and a.id in names:
                        see(a, ty(b))
                    elif isinstance(b, ast.Name) and b.id in names:
                        see(b, ty(a))
            elif isinstance(x, ast.Subscript) and isinstance(x.slice, ast.Name):
                t = ty(x.value)
                see(x.slice, t.key if isinstance(t, (DictT, CounterT)) else None)
            elif isinstance(x, ast.Call) and isinstance(x.func, ast.Attribute) and x.func.attr in ("count", "index", "get") and x.args:
                see(x.args[0], inside(ty(x.func.value)))
            elif isinstance(x, ast.Call) and isinstance(x.func, ast.Name) and isinstance(self.module.lookup(x.func.id), FuncInfo):
                for a, (_, t) in zip(x.args, self.module.lookup(x.func.id).params):
                    see(a, None if has_var(t) else t)
        return {k: t for k, t in found.items() if t not in (INT, BOOL)}

    def quantifier(self, n, is_forall):
        kws = {k.arg: k.value for k in n.keywords}
        trig = kws.pop("triggers", None)
        if len(n.args) != 1:
            self.err(n, "expected exactly one lambda")
        types = {k: self.type_of(t) for k, t in kws.items()}
        ps = self.params_of_lambda(n.args[0], {**self.guess_types(n.args[0]), **types})
        if set(kws) - {p for p, _ in ps} or not ps:
            self.err(n, "keyword arguments give the types of the lambda's parameters, e.g. forall(lambda k: ..., k=str)")
        vs = [(p, V(self.raw(p, t), t)) for p, t in ps]
        with self.bound(vs):
            body = self.cond(n.args[0].body)
            pats = None
            if trig is not None:
                tb = trig.body if isinstance(trig, ast.Lambda) and [a.arg for a in trig.args.args] == [p for p, _ in ps] else None
                if tb is None:
                    self.err(trig, "triggers= takes a lambda with the same parameters as the quantifier")
                ts = [self.ev(t).term for t in (tb.elts if isinstance(tb, ast.Tuple) else [tb])]
                pats = [MultiPattern(*ts)]
        if pats is None and not pick_triggers([v.term for _, v in vs], body):
            self.hints.append((self.module, n, "Z3 has no trigger for this quantifier, so it rarely finds the values to use; mention xs[i] or a @spec function of the variables"))
        try:
            return V(quantify(is_forall, [v.term for _, v in vs], body, pats), BOOL)
        except z3.Z3Exception:
            self.err(trig or n, "invalid trigger: use terms such as xs[i] or f(x) that mention every variable and contain no arithmetic")

    def quantified_gen(self, gen, is_forall, node):
        """all(... for ...) / any(... for ...)"""
        if not isinstance(gen, (ast.GeneratorExp, ast.ListComp)):
            v = self.ev(gen)
            if v.ty != ListT(BOOL):
                self.err(node, "all/any take a generator expression or a list[bool]")
            t, i = self.w.th(v.ty), z3.Int("i")
            g, b = z3.And(0 <= i, i < t.len(v.term)), t.idx(v.term, i)
            return V(quantify(is_forall, [i], z3.Implies(g, b) if is_forall else z3.And(g, b)), BOOL)

        def go(gens):
            if not gens:
                return self.cond(gen.elt)
            g = gens[0]
            it = self.iterate(g.iter)
            if it.kind == "seq":
                h = self.raw(g.target.id if isinstance(g.target, ast.Name) else "k", INT)
                guard, elem = z3.And(it.h0 <= h, h < it.hn), it.at(h)
            else:
                h = self.raw("key", it.keys.ty.elem)
                guard, elem = self.w.th(it.keys.ty).has(it.keys.term, h), it.at(h)
            with self.bound(self.destructure(g.target, elem)), self.under(guard):
                conds = []
                for c in g.ifs:
                    with self.under(*conds):
                        conds.append(self.cond(c))
                with self.under(*conds):
                    body = go(gens[1:])
            guard = And(guard, *conds)
            return quantify(is_forall, [h], z3.Implies(guard, body) if is_forall else z3.And(guard, body))

        return V(go(gen.generators), BOOL)

    def ev_ListComp(self, n, want, any_order=False):
        g = n.generators[0]
        if len(n.generators) != 1:
            self.err(n, "list comprehensions with several `for` parts are not supported; write a loop with an invariant")
        want = self._want(want, ListT)
        it = self.iterate(g.iter)
        if it.kind != "seq":
            if self.ghost and not any_order:
                self.err(n, "sets and dicts have no fixed order, so this list has no single value in a contract; use sorted(...), or describe the result with all(...)")
            ks, at = ListT(it.keys.ty.elem), it.at
            keys = self.w.set_list(ks.elem, it.keys.term, num(0) if self.ghost else self.fresh("order", INT, n))
            kt = self.w.th(ks)
            it = It("seq", num(0), kt.len(keys), lambda h: at(kt.idx(keys, h)), lambda h: kt.idx(keys, h), it.root)
        i = self.raw("i", INT)
        h = add(it.h0, i)
        size = it.hn if z3.is_int_value(it.h0) and it.h0.as_long() == 0 else it.hn - it.h0
        guard = z3.And(0 <= i, i < size)
        with self.bound(self.destructure(g.target, it.at(h))), self.under(guard):
            conds = []
            for c in g.ifs:
                with self.under(*conds):
                    conds.append(self.cond(c))
            with self.under(*conds):
                e = self.ev_as(n.elt, want.elem) if want else self.ev(n.elt)
            if has_unknown(e.ty):
                self.err(n.elt, "cannot tell the element type; assign to an annotated variable")
            if not self.ghost and e.place and self.mutable(e.ty):
                self.err(n.elt, "this list would share mutable elements with its source; copy each element")
        ty = ListT(e.ty)
        r, t = self.fresh("comp", ty, n), self.w.th(ty)
        if g.ifs:
            self.filtered(t, r, i, size, guard, And(*conds), e.term, it.trig and it.trig(h))
            return V(r, ty)
        self.assume(t.len(r) == size)
        pats = [t.idx(r, i)] + ([it.trig(h)] if it.trig else [])
        self.assume(z3.ForAll([i], z3.Implies(guard, t.idx(r, i) == e.term), patterns=pats))
        return V(r, ty)

    def filtered(self, t, r, i, size, guard, keep, elem, trig):
        """[elem for ... if keep]: `src` says which source position each result came from (in
        increasing order), `dst` where each kept source position went."""
        I = z3.IntSort()
        src, dst = z3.Function(str(self.raw("src", INT)), I, I), z3.Function(str(self.raw("dst", INT)), I, I)
        j, m = self.raw("j", INT), t.len(r)
        at = lambda e: z3.substitute(e, (i, src(j)))
        inside = z3.And(0 <= j, j < m)
        self.assume(z3.If(size > 0, m <= size, m == 0))
        self.assume(z3.ForAll([j], z3.Implies(inside, z3.And(at(guard), at(keep), t.idx(r, j) == at(elem))), patterns=[t.idx(r, j), src(j)]))
        self.assume(z3.ForAll([i, j], z3.Implies(z3.And(0 <= i, i < j, j < m), src(i) < src(j)), patterns=[MultiPattern(src(i), src(j))]))
        pats = [dst(i)] + ([trig] if trig is not None else [p for p in pick_triggers([i], keep)])
        self.assume(z3.ForAll([i], z3.Implies(z3.And(guard, keep), z3.And(0 <= dst(i), dst(i) < m, src(dst(i)) == i)), patterns=pats))

    def destructure(self, target, s):
        """Match a loop target against an element structure -> [(name, V)]"""
        if isinstance(target, ast.Name):
            return [(target.id, self.pack(s, target))]
        if isinstance(target, (ast.Tuple, ast.List)):
            if isinstance(s, V):
                if not isinstance(s.ty, TupleT):
                    self.err(target, f"cannot unpack a value of type {s.ty}")
                s = [self._step(s, ("field", i)) for i in range(len(s.ty.elems))]
            if len(s) != len(target.elts):
                self.err(target, f"expected {len(s)} names to unpack into")
            return [x for t, e in zip(target.elts, s) for x in self.destructure(t, e)]
        self.err(target, "unsupported loop target")

    def pack(self, s, node):
        """An element structure as one tuple. It still belongs to the container its mutable parts are in."""
        if isinstance(s, V):
            return s
        vs = [self.pack(x, node) for x in s]
        ty = TupleT(tuple(v.ty for v in vs))
        roots = {v.place.root for v in vs if v.place and self.mutable(v.ty)} if not self.ghost else set()
        if len(roots) > 1:
            self.err(node, f"this tuple would share mutable values with {' and '.join(f'`{r}`' for r in sorted(roots))}; unpack it, e.g. `for a, b in zip(...)`")
        return V(self.w.make(ty, [v.term for v in vs]), ty, Place(roots.pop(), (("pack", None),)) if roots else None)

    def is_builtin_call(self, n, *names):
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id not in self.locals and n.func.id not in self.st.env:
            b = self.module.lookup(n.func.id)
            return b.name if isinstance(b, Builtin) and b.name in names else None
        return None

    def iterate(self, n) -> It:
        w = self.w
        b = self.is_builtin_call(n, "py:range", "py:enumerate", "py:zip", "py:reversed")
        if b:
            if any(k.arg != "start" or b != "py:enumerate" for k in n.keywords) or not n.args:
                self.err(n, "unsupported arguments")
        if b == "py:range":
            xs = [self.ev_as(a, INT).term for a in n.args]
            lo, hi = (num(0), xs[0]) if len(xs) == 1 else xs[:2]
            step = int_literal(n.args[2]) if len(xs) == 3 else 1
            if step == 0:
                self.err(n, "the step of range() cannot be zero")
            if step is None:
                s = xs[2]
                self.fails("ValueError", s == 0, s > 0, "the step of range() must be positive here (a negative step has to be a constant)", n)
                return It("seq", num(0), z3.If(z3.And(hi > lo, s > 0), (hi - lo + s - 1) / s, num(0)), lambda h: V(add(lo, h * s), INT))
            if step == 1:
                return It("seq", lo, z3.If(hi > lo, hi, lo), lambda h: V(h, INT), is_range=True)
            s = abs(step)
            span = hi - lo if step > 0 else lo - hi
            return It("seq", num(0), z3.If(span > 0, (span + num(s - 1)) / num(s), num(0)), lambda h: V(add(lo, h * num(step)), INT))
        if b == "py:enumerate":
            start = n.args[1] if len(n.args) > 1 else n.keywords[0].value if n.keywords else None
            base = self.iterate(n.args[0])
            s = num(0) if start is None else self.ev_as(start, INT).term
            if base.kind != "seq":
                self.err(n, "enumerate over an unordered collection is not supported")
            return replace(base, at=lambda h: [V(add(s, h if not base.is_range else h - base.h0), INT), base.at(h)], is_range=False)
        if b == "py:zip":
            its = [self.iterate(a) for a in n.args]
            if any(i.kind != "seq" or i.is_range for i in its):
                self.err(n, "zip is only supported for lists and strings")
            m = its[0].hn
            for i in its[1:]:
                m = z3.If(i.hn < m, i.hn, m)
            if sum(1 for i in its if i.root) > 1:
                roots = tuple(i.root for i in its if i.root)
            else:
                roots = next((i.root for i in its if i.root), None)
            return It("seq", num(0), m, lambda h: [i.at(h) for i in its], root=roots)
        if b == "py:reversed":
            i = self.iterate(n.args[0])
            if i.kind != "seq":
                self.err(n, "reversed needs a list or range")
            return replace(i, at=lambda h: i.at(i.h0 + i.hn - 1 - h), trig=None, is_range=False)
        method = None
        if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) and n.func.attr in ("items", "keys", "values") and not n.args:
            v = self.ev(n.func.value)
            if isinstance(v.ty, (DictT, CounterT)):
                method = n.func.attr
            else:
                v = self.ev(n)
        else:
            v = self.ev(n)
        if v.term is None:
            self.err(n, "iterating over an empty literal")
        root = v.place.root if v.place and not self.ghost and self.mutable(v.ty) else None
        if v.ty == STR:
            t = w.th(STR)
            return It("seq", num(0), t.len(v.term), lambda h: V(w.char(t.idx(v.term, h)), STR), lambda h: t.idx(v.term, h))
        if isinstance(v.ty, (ListT, DequeT)):
            t = w.th(v.ty)
            return It("seq", num(0), t.len(v.term), lambda h: self._step(v, ("idx", h)), lambda h: t.idx(v.term, h), root)
        if isinstance(v.ty, SetT):
            return It("set", at=lambda x: V(x, v.ty.elem), root=root, keys=v)
        if isinstance(v.ty, (DictT, CounterT)):
            keys = V(self.keys_of(v), SetT(v.ty.key))
            val = lambda x: self._step(v, ("key", x))
            at = {"items": lambda x: [V(x, v.ty.key), val(x)], "values": val}.get(method, lambda x: V(x, v.ty.key))
            return It("set", at=at, root=root, keys=keys)
        self.err(n, f"cannot iterate over {v.ty}")

    def keys_of(self, v):
        w = self.w
        m, s = w.th(v.ty), w.th(SetT(v.ty.key))
        if not hasattr(m, "keys"):
            f = m.keys = w.fn("dkeys", v.ty, m.sort, s.sort)
            d, k = z3.Const("m", m.sort), z3.Const("k", w.sort(v.ty.key))
            w.ax("dkeys has", [d, k], s.has(f(d), k) == m.has(d, k), s.has(f(d), k), MultiPattern(f(d), m.has(d, k)))
            w.ax("dkeys len", [d], s.len(f(d)) == m.len(d), f(d))
        return m.keys(v.term)

    # ------------------------------------------------------------ calls
    def ev_Call(self, n, want):
        if isinstance(n.func, ast.Attribute):
            return self.method_call(n, want)
        if not isinstance(n.func, ast.Name):
            self.err(n, "unsupported call")
        name = n.func.id
        if name in self.st.env or name in self.locals:
            self.err(n, f"`{name}` is a local variable; calling function values is not supported")
        f = self.module.lookup(name)
        if isinstance(f, FuncInfo):
            return self.user_call(f, None, n, want)
        if isinstance(f, ClassInfo):
            return self.construct(f, n)
        if isinstance(f, Builtin):
            if f.name in DSL:
                return self.dsl_call(f.name, n, want)
            g = getattr(self, "py_" + f.name[3:], None)
            if g:
                if n.keywords and f.name not in ("py:sorted", "py:min", "py:max") or any(isinstance(a, ast.Starred) for a in n.args):
                    self.err(n, f"keyword and * arguments are not supported for {name}()")
                return g(n, want)
        if isinstance(f, Opaque):
            self.err(n, f"cannot call `{name}`: {f.why}")
        self.err(n, f"`{name}` is not supported by pyverus" if f else f"unknown function `{name}`")

    def dsl_call(self, name, n, want):
        if not self.ghost:
            self.err(n, f"{name}(...) is specification-only; it cannot be used in code that runs")
        if name in ("forall", "exists"):
            return self.quantifier(n, name == "forall")
        if n.keywords:
            self.err(n, f"{name} takes no keyword arguments")
        if name == "implies" and len(n.args) == 2:
            a = self.cond(n.args[0])
            with self.under(a):
                b = self.cond(n.args[1])
            return V(z3.Implies(a, b), BOOL)
        if name == "iff" and len(n.args) == 2:
            return V(self.cond(n.args[0]) == self.cond(n.args[1]), BOOL)
        if name == "old" and len(n.args) == 1:
            if not self.entry:
                self.err(n, "old(...) is only meaningful in functions with parameters, outside `requires`")
            env = {**self.st.env, **self.entry}
            saved, self.st.env = self.st.env, env
            try:
                v = self.ev(n.args[0], want)
            finally:
                self.st.env = saved
            return V(v.term, v.ty)
        if name == "permutation" and len(n.args) == 2:
            a = self.ev(n.args[0])
            b = self.ev_as(n.args[1], a.ty)
            if not isinstance(a.ty, ListT):
                self.err(n, "permutation compares two lists")
            t, x = self.w.th(a.ty), self.raw("x", a.ty.elem)
            ca, cb = t.count(a.term, x), t.count(b.term, x)
            return V(And(t.len(a.term) == t.len(b.term), z3.ForAll([x], ca == cb, patterns=[ca, cb])), BOOL)
        self.err(n, f"{name}(...) cannot be used here, or has the wrong number of arguments")

    def match_args(self, params, defaults, n, skip=0):
        """Pair call arguments with parameters -> {param: arg node or default}"""
        names = [p for p, _ in params][skip:]
        if any(isinstance(a, ast.Starred) for a in n.args) or any(k.arg is None for k in n.keywords):
            self.err(n, "* and ** arguments are not supported")
        if len(n.args) > len(names):
            self.err(n, f"too many arguments (expected {len(names)})")
        got = dict(zip(names, n.args))
        for k in n.keywords:
            if k.arg not in names or k.arg in got:
                self.err(n, f"unexpected argument `{k.arg}`")
            got[k.arg] = k.value
        for p in names:
            if p not in got and p not in defaults:
                self.err(n, f"missing argument `{p}`")
        # keep Python's evaluation order: arguments as written, defaults last
        return got

    def construct(self, c, n):
        ty = ClassT(c.name)
        if c.plain:
            if self.ghost:
                self.err(n, f"{c.name}(...) runs code, so it cannot be used in specifications or proofs")
            return self.user_call(c.methods["__init__"], V(self.fresh(c.name.lower(), ty, n), ty), n, None)
        args = self.match_args(c.fields, c.defaults, n)
        tys = dict(c.fields)
        vs = {p: self.ev_as(a, tys[p]) for p, a in args.items()}
        vs = {p: self.consume(v, args[p]).term for p, v in vs.items()}
        for p, d in c.defaults.items():
            if p not in vs:
                vs[p] = self.default(c, p, d, tys[p]).term
        return V(self.w.make(ty, [vs[p] for p, _ in c.fields]), ty)

    def default(self, c, p, d, ty):
        with self.scope(c.module, {}):
            if self.is_builtin_call(d, "py:field"):
                k = d.keywords
                if len(k) == 1 and not d.args and k[0].arg == "default_factory" and isinstance(k[0].value, ast.Name) and k[0].value.id in ("list", "dict", "set"):
                    empty = {"list": ListT(UNKNOWN), "dict": DictT(UNKNOWN, UNKNOWN), "set": SetT(UNKNOWN)}[k[0].value.id]
                    return self.coerce(V(None, empty), ty, d)
                self.err(d, "only field(default_factory=list/dict/set) is supported")
            if not isinstance(d, (ast.Constant, ast.UnaryOp)):
                self.err(d, "only constants are supported as field defaults")
            return self.ev_as(d, ty)

    def unify(self, p, a, m, node):
        if isinstance(p, VarT):
            if has_unknown(a):
                return
            if self.mutable(a):
                self.err(node, f"type parameter {p} can only stand for immutable types, not {a}")
            if isinstance(a, UnionT) or a == NONE:
                self.err(node, f"type parameter {p} cannot stand for {a}: generic code assumes that a {p} is never None")
            m[p.name] = self.join_types(m[p.name], a, node) if p.name in m else a
        elif isinstance(p, UnionT):  # T | None, or a union of concrete types
            rest = [x for x in (a.members if isinstance(a, UnionT) else (a,)) if x != NONE]
            for x in p.members:
                if has_var(x) and len(rest) == 1:
                    self.unify(x, rest[0], m, node)
        elif isinstance(a, UnionT) and not isinstance(p, UnionT):
            for x in a.members:
                if type(x) is type(p):
                    self.unify(p, x, m, node)
        elif isinstance(p, (ListT, SetT, DequeT, CounterT)) and type(a) is type(p):
            self.unify(p.elem, a.elem, m, node)
        elif isinstance(p, DictT) and isinstance(a, DictT):
            self.unify(p.key, a.key, m, node)
            self.unify(p.val, a.val, m, node)
        elif isinstance(p, TupleT) and isinstance(a, TupleT) and len(a.elems) == len(p.elems):
            for x, y in zip(p.elems, a.elems):
                self.unify(x, y, m, node)

    def user_call(self, f: FuncInfo, recv: V | None, n, want):
        if f.broken or any(e.node is f.node for e in f.module.errors):
            self.err(n, f"`{f.name}` has an error in its definition")
        if f.mode != "exec" and not self.ghost:
            self.err(n, f"`{f.name}` is a @{f.mode} function; it cannot be used in code that runs")
        if f.mode == "exec" and self.ghost:
            self.err(n, f"`{f.name}` is executable code, so it cannot be used in specifications or proofs; write a @spec function")
        if f.mode == "proof" and (self.contract or self.binders):
            self.err(n, f"a @proof function cannot be called inside a contract, quantifier or @spec function")
        if f.partial and not self.fn.partial:
            self.err(n, f"`{f.name}` is @verify(partial=True) and may run forever, so its callers must be partial too")
        if f.static:
            recv = None
        nodes = self.match_args(f.params, f.defaults, n, 1 if recv else 0)
        ptys = dict(f.params)
        args = {f.params[0][0]: recv} if recv else {}
        if recv:
            nodes = {f.params[0][0]: n if f.init else n.func.value, **nodes}
        generic = any(has_var(t) for _, t in f.params) or has_var(f.ret)
        for p, a in nodes.items():
            if p not in args:
                args[p] = self.ev(a, None if generic else ptys[p])
        tmap: dict = {}
        if generic:
            for p, v in args.items():
                self.unify(ptys[p], v.ty, tmap, nodes[p])
            if want is not None:
                self.unify_missing(f.ret, want, tmap)
            for t in [t for _, t in f.params] + [f.ret]:
                for x in type_vars(t):
                    if x not in tmap:
                        self.err(n, f"cannot work out type parameter {x} of {f.name}")
        before = {p: v.ty for p, v in args.items()}
        args = {p: self.coerce(v, subst(ptys[p], tmap), nodes[p]) for p, v in args.items()}
        for p, d in f.defaults.items():
            if p not in args:
                with self.scope(f.module, {}):
                    args[p] = self.ev_as(d, ptys[p])
        args = {p: args[p] for p, _ in f.params}
        ret = subst(f.ret, tmap)
        own = {t.name for t in getattr(f.node, "type_params", [])}
        if f.key in self.fn.scc and self.measure is not False:
            self.check_decrease(f, args, tmap, own, n)
        if f.mode == "spec":
            return V(self.spec_app(f, [v.term for v in args.values()], tmap, own), ret)

        # aliasing between arguments
        for p in f.modifies:
            v = args[p]
            if before[p] != v.ty:
                self.err(nodes.get(p, n), f"`{f.name}` modifies `{p}`, so the argument must have exactly the type {v.ty}, not {before[p]}")
            if self.allow_mut is not n and not f.init:
                self.err(n, f"`{f.name}` modifies `{ast.unparse(nodes.get(p, n))}`, so call it as a statement of its own, or as `x = {ast.unparse(n.func)}(...)`, and use x")
            for q, u in args.items():
                if q != p and v.place and u.place and u.place.root == v.place.root and self.mutable(u.ty):
                    self.err(nodes.get(q, n), f"`{f.name}` modifies `{p}`, but this argument refers to the same object")

        env = {p: Bind(V(v.term, v.ty), ghost=True) for p, v in args.items()}
        for c in f.requires:
            with self.scope(f.module, env, None, tmap, own, True):
                g = self.cond(c)
            self.oblige(g, f"precondition of {f.name} not satisfied", n, (f.module, c))
        rules = f.mode == "exec"
        if f.tested and any(self.ruled(t) for t in (*ptys.values(), f.ret)):
            self.err(n, "verified code cannot call a @tested function with objects that have a @rule, because `pyverus test` does not check rules")
        if rules:
            for p, v in args.items():
                if not (f.init and p == f.params[0][0]):
                    self.keep_rules(p, V(v.term, ptys[p]) if not has_var(ptys[p]) else V(v.term, v.ty), n, f"the @rule of {v.ty} may not hold for `{p}` in this call")
        may = []
        for exc, c in f.raises:
            with self.scope(f.module, env, None, tmap, own, True):
                g = self.cond(c)
            may.append((exc, g, c))
        for exc, g, c in may:
            # When it raises, the callee may already have changed the arguments it modifies.
            def effect():
                for p in f.modifies:
                    if args[p].place:
                        new = V(self.w.fresh(p, args[p].ty), args[p].ty)
                        self.know_rules(p, new)
                        self.mutate(args[p].place, new.term, n)

            if not self.raising(exc, g, n, certain=False, effect=effect):
                self.oblige(z3.Not(g), f"this call may raise {exc.short}", n, (f.module, c))
        post = dict(env)
        for p in f.modifies:
            new = V(self.fresh(p, args[p].ty, n), args[p].ty)
            post[p] = Bind(new, ghost=True)
        if ret == NONE:
            r = V(self.w.make(NONE, []), NONE)
        else:
            r = V(self.fresh(f.node.name, ret, n), ret)
        for c in f.ensures:
            with self.scope(f.module, post, env, tmap, own, True):
                fact = self.clause(c, r)
            self.assume(fact)
            self.note(f"{f.name}, called on line {n.lineno}, ensures", c, n, module=f.module)
        if rules:
            for p in f.modifies:
                self.know_rules(p, post[p].v)
            self.know_rules("result", r)
        if f.init:
            return V(post[f.params[0][0]].v.term, ret_of_init(f))
        for p in f.modifies:
            if args[p].place:
                self.mutate(args[p].place, post[p].v.term, n)
        return r

    def unify_missing(self, p, a, m):
        fresh: dict = {}
        try:
            self.unify(p, a, fresh, None)
        except Unsupported:
            return
        for k, v in fresh.items():
            m.setdefault(k, v)

    def clause(self, c, r):
        """A postcondition: either a plain condition or `lambda result: condition`."""
        if isinstance(c, ast.Lambda):
            ps = self.params_of_lambda(c)
            if len(ps) != 1:
                self.err(c, "the lambda in ensures takes one parameter: the result")
            saved = dict(self.st.env)
            self.st.env[ps[0][0]] = Bind(r, ghost=True)
            try:
                return self.cond(c.body)
            finally:
                self.st.env = saved
        return self.cond(c)

    # -- spec functions
    def fuel_sort(self):
        if "sort" not in self.fuel_base:
            s = self.fuel_base["sort"] = z3.DeclareSort(self.w.name("Fuel"))
            self.fuel_base["S"] = z3.Function(self.w.name("more"), s, s)
        return self.fuel_base["sort"], self.fuel_base["S"]

    def default_fuel(self, key):
        s, S = self.fuel_sort()
        b = self.fuel_base.setdefault("f:" + key, z3.Const(self.w.name(f"fuel_{key}"), s))
        for _ in range(6 if key.startswith("pyverus.prelude:") else 2):
            b = S(b)
        return b

    def spec_app(self, f, terms, tmap, own):
        """Apply a spec function, adding its definition as an axiom the first time.

        A recursive definition carries "fuel" so that Z3 unfolds it only a few levels."""
        key = (f.key, tuple(sorted((k, v) for k, v in tmap.items())) and str(sorted((k, str(v)) for k, v in tmap.items())))
        if key not in self.spec_decls:
            tys = [subst(t, tmap) for _, t in f.params]
            sorts = [self.w.sort(t) for t in tys] + [self.w.sort(subst(f.ret, tmap))]
            if f.recursive:
                sorts.insert(0, self.fuel_sort()[0])
            tag = "" if not tmap else "[" + ",".join(str(tmap[k]) for k in sorted(tmap)) + "]"
            d = self.spec_decls[key] = z3.Function(self.w.name(f"{f.key}{tag}"), *sorts)
            if f.key not in self.suppress:
                self.define(f, d, tys, tmap, own)
        d = self.spec_decls[key]
        if f.recursive:
            terms = [self.fuel.get(f.key, None) if f.key in self.fuel else self.default_fuel(f.key), *terms]
        return d(*terms)

    def define(self, f, d, tys, tmap, own):
        xs = [V(self.raw(p, t), t) for (p, _), t in zip(f.params, tys)]
        terms = [x.term for x in xs]
        env = {p: Bind(x, ghost=True) for (p, _), x in zip(f.params, xs)}
        fuel = {}
        if f.recursive:
            s, S = self.fuel_sort()
            lv = z3.Const("fuel", s)
            fuel = {k: lv for k in f.scc}
        saved, self.st = self.st, State({}, [])
        try:
            with self.setting(fuel=fuel, binders=self.binders + 1, dry=self.dry + 1, measure=False, path=[]):
                with self.scope(f.module, env, None, tmap, own):
                    body = self.spec_body(f, subst(f.ret, tmap)).term
        finally:
            self.st = saved
        if f.recursive:
            head = d(S(lv), *terms)
            self.w.ax(f"def {f.name}", [lv, *terms], head == body, head)
            self.w.ax(f"fuel {f.name}", [lv, *terms], head == d(lv, *terms), head)
        else:
            head = d(*terms)
            self.w.ax(f"def {f.name}", terms, head == body, *([head] if terms else []))

    def spec_body(self, f, ret):
        def block(stmts):
            if not stmts:
                self.err(f.node, f"@spec function {f.name} can end without returning a value")
            s, rest = stmts[0], stmts[1:]
            if isinstance(s, ast.Return) and s.value:
                return self.ev_as(s.value, ret)
            if isinstance(s, ast.If):
                c = self.cond(s.test)
                env = dict(self.st.env)
                with self.under(c):
                    a = block(s.body + rest)
                self.st.env = dict(env)
                with self.under(z3.Not(c)):
                    b = block(s.orelse + rest)
                self.st.env = env
                return V(z3.If(c, a.term, b.term), ret)
            if isinstance(s, (ast.Assign, ast.AnnAssign)) and s.value:
                tgt = s.targets[0] if isinstance(s, ast.Assign) else s.target
                v = self.ev_as(s.value, self.type_of(s.annotation)) if isinstance(s, ast.AnnAssign) else self.ev(s.value)
                if v.term is None or isinstance(s, ast.Assign) and len(s.targets) != 1:
                    self.err(s, "unsupported assignment in a @spec function")
                for name, x in self.destructure(tgt, V(v.term, v.ty)):
                    self.st.env[name] = Bind(x, ghost=True)
                return block(rest)
            if isinstance(s, ast.Match):
                subj = self.ev(s.subject)
                env = dict(self.st.env)

                def cases(cs):
                    if not cs:
                        return block(rest) if rest else None
                    c, binds = self.pattern(cs[0].pattern, subj)
                    self.st.env = {**env, **{k: Bind(v, ghost=True) for k, v in binds}}
                    if cs[0].guard:
                        with self.under(c):
                            c = And(c, self.cond(cs[0].guard))
                    with self.under(c):
                        a = block(cs[0].body + rest)
                    self.st.env = dict(env)
                    with self.under(z3.Not(c)):
                        b = cases(cs[1:])
                    if b is None:
                        # Falling off the end: only fine if the cases are exhaustive.
                        with self.under(z3.Not(c)):
                            self.oblige(FALSE, "match in a @spec function may not cover every case", s)
                        return a
                    return V(z3.If(c, a.term, b.term), ret)

                return cases(s.cases)
            if is_docstring(s) or isinstance(s, ast.Pass):
                return block(rest)
            self.err(s, f"{type(s).__name__} is not allowed in a @spec function (use if/match, assignments and return)")

        return block(f.body)

    # -- termination
    def rank(self, v, node):
        """A natural number measuring v (for ints: v itself, which must be shown >= 0)."""
        if v.ty == INT:
            return v.term
        if isinstance(v.ty, ListT) and self.w._ranked(v.ty.elem) or isinstance(v.ty, (ClassT, UnionT, TupleT)):
            return self.w.rank(v.ty)(v.term)
        if v.ty == STR or isinstance(v.ty, (ListT, SetT, DictT)):
            return self.w.th(v.ty).len(v.term)
        self.err(node, f"cannot use a value of type {v.ty} as a termination measure")

    def measures(self, nodes):
        with self.in_ghost():
            return [self.rank(self.ev(x), x) for x in nodes]

    @staticmethod
    def decreases_to(old, new):
        """Lexicographic order on tuples of natural numbers."""
        goal = FALSE
        for o, m in reversed(list(zip(old, new))):
            goal = z3.Or(z3.And(0 <= o, m < o), z3.And(m == o, goal))
        return goal

    def check_decrease(self, f, args, tmap, own, n):
        if self.fn.partial:
            return
        for g in (self.fn, f):
            if g.decreases is None:
                self.err(n, f"`{g.name}` is recursive, so it needs a `decreases(...)` clause to show that it terminates")
        env = {p: Bind(V(v.term, v.ty), ghost=True) for p, v in args.items()}
        with self.scope(f.module, env, None, tmap, own, True):
            new = self.measures(f.decreases)
        if len(new) != len(self.measure):
            self.err(n, "mutually recursive functions need `decreases` clauses of the same length")
        self.oblige(self.decreases_to(self.measure, new), "cannot show that the recursion terminates: the `decreases` value may not get smaller", n,
                    (self.fn.module, self.fn.decreases[0]))

    # -- Python built-ins
    def one(self, n, k=1):
        if len(n.args) != k:
            self.err(n, f"{n.func.id if isinstance(n.func, ast.Name) else n.func.attr}() is only supported with {k} argument(s)")
        return n.args[0] if k else None

    def py_len(self, n, want):
        v = self.unwrap(self.ev(self.one(n)), n, (ListT, SetT, DictT, DequeT, CounterT, Prim))
        if isinstance(v.ty, ClassT):
            m = self.w.classes[v.ty.name].methods.get("__len__")
            if not isinstance(m, FuncInfo):
                self.err(n, f"len() needs a method __len__ with @verify in {v.ty}")
            if m.ret != INT or len(m.params) != 1:
                self.err(n, "__len__ has to return int and take no arguments")
            call = ast.copy_location(ast.Call(ast.copy_location(ast.Attribute(n.args[0], "__len__", ast.Load()), n), [], []), n)
            r = self.user_call(m, v, call, None)
            self.fails("ValueError", r.term < 0, r.term >= 0, "__len__ may return a negative number here; promise `r >= 0` in its ensures", n)
            return r
        if v.term is None:
            return V(num(0), INT)
        if isinstance(v.ty, TupleT):
            return V(num(len(v.ty.elems)), INT)
        if v.ty != STR and not isinstance(v.ty, (ListT, SetT, DictT, DequeT, CounterT)):
            self.err(n, f"{v.ty} has no len()")
        return V(self.w.th(v.ty).len(v.term), INT)

    def py_abs(self, n, want):
        x = self.ev_as(self.one(n), INT).term
        return V(z3.If(x >= 0, x, -x), INT)

    def _minmax(self, n, which):
        kws = {k.arg: k.value for k in n.keywords}
        if set(kws) - {"key", "default"} or not n.args:
            self.err(n, f"{which}() takes values or one collection, and the keyword arguments key= and default=")
        order = None
        if len(n.args) == 1:
            v, order = self.as_list(n.args[0], None, which)
        else:
            if "default" in kws:
                self.err(kws["default"], f"{which}() accepts default= only together with a single collection")
            vs = [self.ev(a) for a in n.args]
            if "key" not in kws and not any(x.ty == STR or isinstance(x.ty, TupleT) for x in vs):
                r = self.coerce(vs[0], INT, n.args[0]).term
                for x, a in zip(vs[1:], n.args[1:]):
                    x = self.coerce(x, INT, a).term
                    r = z3.If(x < r, x, r) if which == "min" else z3.If(x > r, x, r)
                return V(r, INT)
            ty = vs[0].ty
            for x, a in zip(vs[1:], n.args[1:]):
                ty = self.join_types(ty, x.ty, a)
            if has_unknown(ty) or not self.ghost and self.mutable(ty):
                self.err(n, f"{which}() would return a second reference to one of its mutable arguments; use an if statement")
            t = self.w.th(ListT(ty))
            xs = t.empty
            for x, a in zip(vs, n.args):
                xs = t.push(xs, self.coerce(x, ty, a).term)
            v = V(xs, t.ty)
        if not self.ghost and v.place and self.mutable(v.ty.elem):
            self.err(n, f"{which}() would return a second reference to a mutable {v.ty.elem}; find its position instead, with key= over range(len(...))")
        t = self.w.th(v.ty)
        ln = t.len(v.term)
        d = self.ev(kws["default"], v.ty.elem) if "default" in kws else None
        if d is None:
            self.fails("ValueError", ln == 0, ln > 0, f"{which}() of a list that may be empty", n)
        x, key = self.sort_key(v, n, kws.get("key"))
        if v.ty == ListT(INT) and key.term.eq(x):
            r = self.w.minmax(which)(v.term)
        else:  # the first item of a stable sort: with equal keys, min and max both return the first
            r = t.idx(self.sort_term(v, n, x, key, z3.BoolVal(which == "max"), order), num(0))
        r = V(r, v.ty.elem)
        if d is None:
            return r
        ty = self.join_types(r.ty, d.ty, n)
        if has_unknown(ty) or not self.ghost and self.mutable(ty):
            self.err(kws["default"], "default= must have an immutable type here")
        return V(z3.If(ln > 0, self.coerce(r, ty, n).term, self.coerce(d, ty, kws["default"]).term), ty)

    def py_min(self, n, want):
        return self._minmax(n, "min")

    def py_max(self, n, want):
        return self._minmax(n, "max")

    def py_sum(self, n, want):
        v = self.ev_as(self.one(n), ListT(INT))
        return V(self.spec_app(prelude().scope["seq_sum"], [v.term], {}, frozenset()), INT)

    def py_sorted(self, n, want):
        v, order = self.as_list(self.one(n), want, "sorted")
        if not self.ghost and v.place and self.mutable(v.ty.elem):
            self.err(n, f"sorted() would create a second list that shares the mutable elements of this {v.ty}; use .sort(), or sort a deepcopy")
        return V(self.sorted_list(v, n, order), v.ty)

    def unordered(self, node):
        if self.is_builtin_call(node, "py:range", "py:enumerate", "py:zip", "py:reversed"):
            return False
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr in ("items", "keys", "values") and not node.args:
            node = node.func.value
        return isinstance(self.ev(node).ty, (SetT, DictT, CounterT))

    def as_list(self, node, want, what):
        """The argument of sorted/min/max as a list -> (V, order). For sets and dicts, whose order
        is not known, `order` maps a number to the list in that order, and V is the list for 0."""
        w = self.w
        if isinstance(node, ast.GeneratorExp):
            v = self.ev_ListComp(ast.copy_location(ast.ListComp(node.elt, node.generators), node), want, any_order=True)
            if self.ghost and self.unordered(node.generators[0].iter):  # only used if the order does not matter
                def order(o):
                    raise AssertionError("not called in contracts")

                order.items = False
                return v, order
            return v, None
        if self.is_builtin_call(node, "py:range", "py:reversed", "py:enumerate", "py:zip"):
            return self.py_list(ast.copy_location(ast.Call(node.func, [node], []), node), want), None
        view = None
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr in ("items", "keys", "values") and not node.args and not node.keywords:
            v = self.unwrap(self.ev(node.func.value), node, (DictT, CounterT))
            if isinstance(v.ty, (DictT, CounterT)):
                view = node.func.attr
            else:
                v = self.ev(node, want)
        else:
            v = self.ev(node, want)
        v = self.unwrap(v, node, (ListT, SetT, DictT, DequeT, CounterT))
        if isinstance(v.ty, (DequeT, CounterT)) and v.term is not None:
            v = V(v.term, v.ty.rep, v.place)
        if isinstance(v.ty, ListT):
            return (self.coerce(v, self._want(want, ListT) or ListT(INT), node) if has_unknown(v.ty) else v), None
        if v.term is None or not isinstance(v.ty, (SetT, DictT)):
            self.err(node, f"{what}() of {v.ty} is not supported")
        if view in ("items", "values"):
            if not self.ghost and self.mutable(v.ty.val):
                self.err(node, f"this would create second references to the mutable values of {v.ty}; go over the keys instead")
            ty = ListT(TupleT((v.ty.key, v.ty.val)) if view == "items" else v.ty.val)
            order = lambda o: w.dict_list(v.ty, v.term, self.keys_of(v), o, view)
        else:
            keys = self.keys_of(v) if isinstance(v.ty, DictT) else v.term
            ty = ListT(v.ty.key if isinstance(v.ty, DictT) else v.ty.elem)
            order = lambda o: w.set_list(ty.elem, keys, o)
        order.items = view == "items"
        return V(order(num(0)), ty), order

    def sorted_list(self, v, n, order=None):
        """The sorted version of the list v; n is the call to sorted() or .sort()."""
        kws = {k.arg: k.value for k in n.keywords}
        if set(kws) - {"key", "reverse"}:
            self.err(n, "sorting takes only the keyword arguments key= and reverse=")
        rev = V(FALSE, BOOL)
        if "reverse" in kws:
            rev = self.ev(kws["reverse"])
            if rev.ty != BOOL:
                self.err(kws["reverse"], f"reverse= must be a bool, found {rev.ty}")
        x, key = self.sort_key(v, n, kws.get("key"))
        return self.sort_term(v, n, x, key, rev.term, order)

    def sort_term(self, v, n, x, key, rev, order):
        xs = v.term
        if order:
            # Can two different items have the same key? If not, the order we start from is irrelevant.
            def decides(ty, k):
                if k.eq(x) or order.items and k.eq(self.w.field(v.ty.elem, x, 0)):
                    return True
                return isinstance(ty, TupleT) and any(decides(t, self.w.field(ty, k, i)) for i, t in enumerate(ty.elems))

            if not decides(key.ty, key.term):
                if self.ghost:
                    self.err(n, "items with equal keys can come in any order here, because sets and dicts have none; add something unique to the key, e.g. key=lambda kv: (kv[1], kv[0]), or describe the result with all(...)")
                xs = order(self.fresh("order", INT, n))
        return self.w.sorted_by(v.ty.elem, xs, x, key.ty, key.term, rev)

    def sort_key(self, v, n, knode):
        """-> (constant standing for an item, its key as a V). Checks that the key works for every item."""
        w = self.w
        x = z3.Const(w.name("elem"), w.sort(v.ty.elem))
        key = V(x, v.ty.elem)
        if knode is not None and not (isinstance(knode, ast.Constant) and knode.value is None):
            if isinstance(knode, ast.Name):  # key=f means key=lambda x: f(x)
                p = "<item>"
                call = ast.Call(ast.Name(knode.id, ast.Load()), [ast.Name(p, ast.Load())], [])
                lam = ast.Lambda(ast.arguments([], [ast.arg(p)], None, [], [], None, []), call)
                for m in ast.walk(lam):
                    if isinstance(m, (ast.expr, ast.arg)):
                        ast.copy_location(m, knode)
            else:
                lam = knode
            if not isinstance(lam, ast.Lambda):
                self.err(knode, "write the key as a lambda, e.g. key=lambda x: x.name" + (", or key=lambda k: d[k] instead of key=d.get" if isinstance(knode, ast.Attribute) and knode.attr == "get" else ""))
            ps = self.params_of_lambda(lam)
            if len(ps) != 1:
                self.err(lam, "a sort key takes exactly one parameter")
            x = self.raw(ps[0][0], v.ty.elem)
            with self.bound([(ps[0][0], V(x, v.ty.elem))]), self.under(w.th(v.ty).has(v.term, x)):
                key = self.ev(lam.body)
        if key.term is None or not w.orderable(key.ty):
            self.err(knode or n, f"values of type {key.ty} cannot be used for sorting; use int, bool, str or a tuple of these" + ("" if knode else ", for example with key="))
        if n.args and self.is_builtin_call(n.args[0], "py:range") and len(n.args[0].args) < 3:
            # Every number in the range is an item: triggered by the key, e.g. by xs[i] in key=lambda i: xs[i]
            t, pats = w.th(v.ty), pick_triggers([x], key.term)
            lo = t.idx(v.term, num(0))
            if pats:
                self.assume(z3.ForAll([x], z3.Implies(z3.And(lo <= x, x < lo + t.len(v.term)), t.idx(v.term, x - lo) == x), patterns=pats))
        return x, key

    def key_reads(self, key, place):
        """A sort key must not look at the list being sorted: Python shows it as empty meanwhile.
        Other fields of the same object, as in self.items.sort(key=lambda i: self.weight[i]), are fine."""
        params = {a.arg for a in key.args.args} if isinstance(key, ast.Lambda) else set()

        def separate(b, attrs):
            v = b.v
            for (kind, k), a in zip(place.steps, attrs):
                fields = self.w.classes[v.ty.name].fields if isinstance(v.ty, ClassT) else []
                i = next((i for i, (f, _) in enumerate(fields) if f == a), None)
                if kind != "field" or i is None:
                    return False
                if i != k:
                    return True
                v = self._step(v, (kind, k))
            return False

        def visit(m):
            attrs, base = [], m
            while isinstance(base, ast.Attribute):
                attrs.insert(0, base.attr)
                base = base.value
            if isinstance(base, ast.Name):
                b = self.st.env.get(base.id)
                if b and base.id not in params and place.root in (base.id, b.borrow) and (b.borrow == place.root or not separate(b, attrs)):
                    self.err(m, f"the sort key reads `{ast.unparse(m)}` while it is being sorted, and Python shows that list as empty meanwhile; use a copy")
                return
            for c in ast.iter_child_nodes(m):
                visit(c)

        visit(key)

    def py_all(self, n, want):
        return self.quantified_gen(self.one(n), True, n)

    def py_any(self, n, want):
        return self.quantified_gen(self.one(n), False, n)

    def py_int(self, n, want):
        v = self.ev(self.one(n))
        if v.ty == STR:
            ok = self.w.str_method("isint", v.term)
            self.fails("ValueError", z3.Not(ok), ok, "this text may not be a whole number; catch the ValueError", n)
            return V(self.w.str_method("int", v.term), INT)
        if v.ty not in (INT, BOOL):
            self.err(n, f"int() of {v.ty} is not supported")
        return self.coerce(V(v.term, v.ty), INT, n)

    def py_bool(self, n, want):
        return V(self.cond(self.one(n)), BOOL)

    def py_ord(self, n, want):
        v, t = self.ev_as(self.one(n), STR), self.w.th(STR)
        c = self.w.as_char(v.term)
        if c is not None:
            return V(c, INT)
        self.need(t.len(v.term) == 1, "ord() needs a string of length 1", n)
        return V(t.idx(v.term, num(0)), INT)

    def py_chr(self, n, want):
        x = self.ev_as(self.one(n), INT).term
        self.need(z3.And(0 <= x, x < 0x110000), "chr() argument may be out of range", n)
        return V(self.w.char(x), STR)

    def py_str(self, n, want):
        v = self.ev(self.one(n))
        if v.ty == STR:
            return V(v.term, STR)
        self.in_exec_only(n, "conversions with str()")
        return V(self.fresh("str", STR, n), STR)

    def py_print(self, n, want):
        self.in_exec_only(n, "calls to print()")
        for a in n.args:
            self.ev(a)
        return V(self.w.make(NONE, []), NONE)

    def py_isinstance(self, n, want):
        self.one(n, 2)
        v, w = self.ev(n.args[0]), self.w
        targets = self.type_of(n.args[1]) if not isinstance(n.args[1], ast.Tuple) else make_union([self.type_of(x) for x in n.args[1].elts])
        targets = targets.members if isinstance(targets, UnionT) else (targets,)
        members = v.ty.members if isinstance(v.ty, UnionT) else (v.ty,)
        if any(t == BOOL and INT in members for t in targets) or any(isinstance(t, (ListT, SetT, DictT, TupleT, VarT)) for t in targets) or any(isinstance(m, VarT) for m in members):
            self.err(n, "this isinstance check cannot be decided from the static types")
        hit = [m for m in members if m in targets or m == BOOL and INT in targets]
        if not isinstance(v.ty, UnionT):
            return V(z3.BoolVal(bool(hit)), BOOL)
        return V(z3.Or(*[w.is_member(v.ty, v.term, m) for m in hit]) if hit else FALSE, BOOL)

    def _copyable(self, v, n):
        parts = (v.ty.elem,) if isinstance(v.ty, (ListT, SetT, DequeT, CounterT)) else (v.ty.val,)
        if not self.ghost and any(self.mutable(p) for p in parts):
            self.err(n, f"this copy is shallow, so it would share the mutable elements of {v.ty}; use copy.deepcopy")

    def py_list(self, n, want):
        if not n.args:
            return self.ev_List(ast.copy_location(ast.List([], ast.Load()), n), want)
        a = self.one(n)
        if self.is_builtin_call(a, "py:range", "py:reversed", "py:enumerate", "py:zip"):
            g = ast.comprehension(ast.Name("_x", ast.Store()), a, [], 0)
            c = ast.fix_missing_locations(ast.copy_location(ast.ListComp(ast.copy_location(ast.Name("_x", ast.Load()), n), [g]), n))
            return self.ev_ListComp(c, want)
        v, order = self.as_list(a, want, "list")
        if order:
            if self.ghost:
                self.err(n, "list() of a set or dict can be in any order, so it has no single value in a contract")
            return V(self.ssa(order(self.fresh("order", INT, n)), v.ty, "list"), v.ty)
        self._copyable(v, n)
        return V(v.term, v.ty)

    def py_deque(self, n, want):
        want = self._want(want, DequeT)
        if not n.args:
            return V(self.w.th(want).empty, want) if want else V(None, DequeT(UNKNOWN))
        v = self.py_list(n, ListT(want.elem) if want else None)
        return V(v.term, DequeT(v.ty.elem))

    def py_Counter(self, n, want):
        want = self._want(want, CounterT)
        if not n.args:
            return V(self.w.th(want).empty, want) if want else V(None, CounterT(UNKNOWN))
        v, order = self.as_list(self.one(n), ListT(want.elem) if want else None, "Counter")
        ty = CounterT(v.ty.elem)
        self.module.check_type(ty, n)
        return V(self.w.counter_of(v.ty.elem)(v.term), ty)

    def py_set(self, n, want):
        if not n.args:
            want = self._want(want, SetT)
            return V(self.w.th(want).empty, want) if want else V(None, SetT(UNKNOWN))
        v = self.ev(self.one(n))
        if isinstance(v.ty, SetT):
            return V(v.term, v.ty)
        if isinstance(v.ty, DictT):
            return V(self.keys_of(v), SetT(v.ty.key))
        if not isinstance(v.ty, ListT) or v.term is None:
            self.err(n, f"set() of {v.ty} is not supported")
        self.module.check_type(SetT(v.ty.elem), n)
        return V(self.w.set_of_list(v.ty.elem)(v.term), SetT(v.ty.elem))

    def py_dict(self, n, want):
        if n.args:
            v = self.ev(self.one(n))
            if isinstance(v.ty, DictT):
                self._copyable(v, n)
                return V(v.term, v.ty)
            if isinstance(v.ty, CounterT):  # keys are hashable and values are int, so nothing is shared
                return V(v.term, v.ty.rep)
            self.err(n, "dict() only copies another dict or a Counter")
        return self.ev_Dict(ast.copy_location(ast.Dict([], []), n), want)

    def py_deepcopy(self, n, want):
        v = self.ev(self.one(n), want)
        return V(v.term, v.ty)

    # -- methods
    MUTATORS = {
        "append": 1, "pop": None, "extend": 1, "insert": 2, "clear": 0, "reverse": 0, "remove": 1, "sort": 0, "add": 1, "discard": 1, "update": 1,
        "appendleft": 1, "popleft": 0, "setdefault": 2,
    }  # fmt: skip

    def method_call(self, n, want):
        name, on = n.func.attr, n.func.value
        x = self.module.lookup(on.id) if isinstance(on, ast.Name) and on.id not in self.st.env and on.id not in self.locals else None
        if isinstance(x, Library):
            g = x.module.scope.get(name)
            if not isinstance(g, FuncInfo):
                self.err(n, f"pyverus has no contract for {on.id}.{name}; wrap it in a @tested or @trusted function")
            return self.user_call(g, None, n, want)
        if isinstance(x, ClassInfo):
            g = x.methods.get(name)
            if not isinstance(g, FuncInfo) or not g.static:
                self.err(n, f"{on.id}.{name} is not a @staticmethod that pyverus checks")
            return self.user_call(g, None, n, want)
        v = self.ev(on)
        if isinstance(v.ty, UnionT):
            ms = [m for m in v.ty.members if isinstance(m, ClassT) and name in self.w.classes[m.name].methods]
            v = self.coerce(v, ms[0], n) if len(ms) == 1 else self.unwrap(v, n, (ListT, SetT, DictT, DequeT, CounterT, Prim))
        if isinstance(v.ty, ClassT):
            m = self.w.classes[v.ty.name].methods.get(name)
            if isinstance(m, FuncInfo) and m.prop:
                self.err(n, f"`{name}` is a @property, so it is used without parentheses")
            if name.startswith("__"):
                self.err(n, f"{name} cannot be called directly")
            if isinstance(m, FuncInfo):
                return self.user_call(m, v, n, want)
            self.err(n, f"cannot call {v.ty}.{name}: {m.why}" if m else f"{v.ty} has no method `{name}`")
        if n.keywords and name != "sort":
            self.err(n, f"keyword arguments of .{name}() are not supported")
        if v.term is None:
            self.err(n, "method call on an empty literal")
        kind = "deque" if isinstance(v.ty, DequeT) else "counter" if isinstance(v.ty, CounterT) else "str" if v.ty == STR else "list" if isinstance(v.ty, ListT) else "set" if isinstance(v.ty, SetT) else "dict" if isinstance(v.ty, DictT) else None
        f = getattr(self, f"m_{kind}_{name}", None)
        if f is None and kind == "str" and name in self.STR_METHODS:
            return self.str_method(v, name, n)
        if f is None:
            self.err(n, f"method .{name}() of {v.ty} is not supported")
        if name in self.MUTATORS and kind != "str":
            if self.ghost:
                self.err(n, "specification and proof code cannot modify values")
            if self.allow_mut is not n:
                self.err(n, f".{name}() modifies the {kind}, so use it as a statement of its own, or as `x = ....{name}(...)`")
        return f(v, self.w.th(v.ty), n)

    # what each string method takes, and what it returns; more in World.str_method
    STR_METHODS = {
        **{m: ((), STR) for m in ("upper", "lower", "casefold", "capitalize", "title", "swapcase")},
        **{m: ((STR,), STR) for m in ("strip", "lstrip", "rstrip")},
        **{m: ((), BOOL) for m in ("isdigit", "isdecimal", "isnumeric", "isalpha", "isalnum", "isspace", "isupper", "islower", "isidentifier", "isascii")},
        "removeprefix": ((STR,), STR), "removesuffix": ((STR,), STR), "replace": ((STR, STR), STR),
        "find": ((STR,), INT), "rfind": ((STR,), INT), "count": ((STR,), INT),
        "split": ((STR,), ListT(STR)), "splitlines": ((), ListT(STR)), "join": ((ListT(STR),), STR),
    }  # fmt: skip

    def str_method(self, v, name, n):
        want, ret = self.STR_METHODS[name]
        optional = name in ("strip", "lstrip", "rstrip", "split")
        if len(n.args) != len(want) and not (optional and not n.args):
            self.err(n, f".{name}() is only supported with {len(want)} argument(s)" + (" or none" if optional else ""))
        if name == "join":
            xs, order = self.as_list(n.args[0], ListT(STR), "join")
            if order:
                if self.ghost:
                    self.err(n, "the items of a set or dict can be joined in any order, so this has no single value in a contract")
                xs = V(order(self.fresh("order", INT, n)), xs.ty)
            args = [self.coerce(xs, ListT(STR), n).term]
        else:
            args = [self.ev_as(a, t).term for a, t in zip(n.args, want)]
        if name == "split" and args:
            ln = self.w.th(STR).len(args[0])
            self.fails("ValueError", ln == 0, ln > 0, "the separator of split() may be empty", n)
        return V(self.w.str_method(name, v.term, *args), ret)

    # -- deque and Counter
    def m_deque_append(self, v, t, n):
        return self._put(v, t.push(v.term, self._elem(v, self.one(n))), n)

    def m_deque_appendleft(self, v, t, n):
        return self._put(v, t.cat(t.push(t.empty, self._elem(v, self.one(n))), v.term), n)

    def m_deque_pop(self, v, t, n):
        self.one(n, 0)
        ln = t.len(v.term)
        self.fails("IndexError", ln == 0, ln > 0, "pop() from a deque that may be empty", n)
        return self._put(v, t.slice(v.term, num(0), ln - 1), n, V(t.idx(v.term, ln - 1), v.ty.elem))

    def m_deque_popleft(self, v, t, n):
        self.one(n, 0)
        ln = t.len(v.term)
        self.fails("IndexError", ln == 0, ln > 0, "popleft() from a deque that may be empty", n)
        return self._put(v, t.slice(v.term, num(1), ln), n, V(t.idx(v.term, num(0)), v.ty.elem))

    def m_deque_clear(self, v, t, n):
        self.one(n, 0)
        return self._put(v, t.empty, n)

    m_counter_clear = m_deque_clear

    def m_deque_copy(self, v, t, n):
        self.one(n, 0)
        self._copyable(v, n)
        return V(v.term, v.ty)

    m_counter_copy = m_deque_copy

    def m_deque_count(self, v, t, n):
        self.comparable(v.ty.elem, n)
        return V(t.count(v.term, self.ev_as(self.one(n), v.ty.elem).term), INT)

    def m_deque_extend(self, v, t, n):
        if self.mutable(v.ty.elem):
            self.err(n, "extending with mutable elements would create aliases; append them one by one")
        ys, order = self.as_list(self.one(n), ListT(v.ty.elem), "extend")
        if order:
            ys = V(order(self.fresh("order", INT, n)), ys.ty)
        return self._put(v, t.cat(v.term, self.coerce(ys, ListT(v.ty.elem), n).term), n)

    def m_counter_most_common(self, v, t, n):
        """The same as sorting the items by falling count; items with equal counts come in the order
        in which they were first counted, which is not modelled."""
        if self.ghost:
            self.err(n, "most_common() can list equal counts in any order, so it has no single value in a contract; describe the result")
        w, d = self.w, V(v.term, v.ty.rep)
        ety = TupleT((v.ty.elem, INT))
        xs = w.dict_list(d.ty, d.term, self.keys_of(d), self.fresh("order", INT, n), "items")
        x = self.raw("item", ety)
        r = w.sorted_by(ety, xs, x, INT, -w.field(ety, x, 1), FALSE)
        lt = w.th(ListT(ety))
        if n.args:
            k = self.ev_as(self.one(n), INT).term
            self.need(k >= 0, "the number for most_common() may be negative", n)
            r = lt.slice(r, num(0), k)
        return V(self.ssa(r, ListT(ety), "common"), ListT(ety))

    def _none(self):
        return V(self.w.make(NONE, []), NONE)

    def _put(self, v, term, n, result=None):
        if v.place:
            self.mutate(v.place, term, n)
        return result or self._none()

    def _elem(self, v, node, ty=None):
        return self.consume(self.ev_as(node, ty or v.ty.elem), node).term

    def m_list_append(self, v, t, n):
        x = self._elem(v, self.one(n))
        return self._put(v, t.push(v.term, x), n)

    def _cut(self, t, xs, i):
        return t.cat(t.slice(xs, num(0), i), t.slice(xs, i + 1, t.len(xs)))

    def m_list_pop(self, v, t, n):
        xs, ln = v.term, t.len(v.term)
        if not n.args or int_literal(n.args[0]) == -1:
            self.fails("IndexError", ln == 0, ln > 0, "pop() from a list that may be empty", n)
            return self._put(v, t.slice(xs, num(0), ln - 1), n, V(t.idx(xs, ln - 1), v.ty.elem))
        i = self.index(v, self.one(n))
        self.in_range(i, ln, n.args[0], "pop index may be out of range", n, small=True)
        return self._put(v, self._cut(t, xs, i), n, V(t.idx(xs, i), v.ty.elem))

    def m_list_extend(self, v, t, n):
        return self.extend(v, self.ev_as(self.one(n), v.ty), n)

    def extend(self, v, ys, n):
        if self.mutable(v.ty.elem):
            self.err(n, "extending with mutable elements would create aliases; append them one by one")
        return self._put(v, self.binop(ast.Add(), V(v.term, v.ty), V(ys.term, ys.ty), n).term, n)

    def m_list_insert(self, v, t, n):
        self.one(n, 2)
        i = self.index(v, n.args[0])
        self.need(z3.And(0 <= i, i <= t.len(v.term)), "insert position may be out of range", n)
        x = self._elem(v, n.args[1])
        return self._put(v, t.cat(t.push(t.slice(v.term, num(0), i), x), t.slice(v.term, i, t.len(v.term))), n)

    def m_list_clear(self, v, t, n):
        return self._put(v, t.empty, n)

    m_set_clear = m_dict_clear = m_list_clear

    def m_list_reverse(self, v, t, n):
        return self._put(v, self.w.reverse(v.ty)(v.term), n)

    def m_list_remove(self, v, t, n):
        self.comparable(v.ty.elem, n)
        x = self.ev_as(self.one(n), v.ty.elem).term
        self.fails("ValueError", z3.Not(t.has(v.term, x)), t.has(v.term, x), "remove() of an element that may be absent", n)
        return self._put(v, self._cut(t, v.term, t.pos(v.term, x)), n)

    def m_list_sort(self, v, t, n):
        if n.args:
            self.err(n, "sort() takes only keyword arguments: key= and reverse=")
        for k in n.keywords:
            if v.place and k.arg == "key":
                self.key_reads(k.value, v.place)
        return self._put(v, self.sorted_list(v, n), n)

    def m_list_copy(self, v, t, n):
        self._copyable(v, n)
        return V(v.term, v.ty)

    m_dict_copy = m_list_copy

    def m_set_copy(self, v, t, n):
        return V(v.term, v.ty)

    def m_list_count(self, v, t, n):
        self.comparable(v.ty.elem, n)
        return V(t.count(v.term, self.ev_as(self.one(n), v.ty.elem).term), INT)

    def m_list_index(self, v, t, n):
        self.comparable(v.ty.elem, n)
        x = self.ev_as(self.one(n), v.ty.elem).term
        self.fails("ValueError", z3.Not(t.has(v.term, x)), t.has(v.term, x), "index() of an element that may be absent", n)
        return V(t.pos(v.term, x), INT)

    def m_set_add(self, v, t, n):
        return self._put(v, t.add(v.term, self._elem(v, self.one(n))), n)

    def m_set_discard(self, v, t, n):
        return self._put(v, t.rem(v.term, self._elem(v, self.one(n))), n)

    def m_set_remove(self, v, t, n):
        x = self._elem(v, self.one(n))
        self.fails("KeyError", z3.Not(t.has(v.term, x)), t.has(v.term, x), "remove() of an element that may be absent", n)
        return self._put(v, t.rem(v.term, x), n)

    def m_set_issubset(self, v, t, n):
        return V(t.sub(v.term, self.ev_as(self.one(n), v.ty).term), BOOL)

    def m_dict_get(self, v, t, n):
        if self.mutable(v.ty.val) and not self.ghost:
            self.err(n, "get() would create an alias of a mutable value; test `key in d` and use d[key]")
        k = self.ev_as(n.args[0], v.ty.key).term
        has, val = t.has(v.term, k), V(t.get(v.term, k), v.ty.val)
        if len(n.args) == 1:
            d = V(self.w.make(NONE, []), NONE)
        else:
            self.one(n, 2)
            d = self.ev(n.args[1], v.ty.val)
        ty = self.join_types(val.ty, d.ty, n)
        return V(z3.If(has, self.coerce(val, ty, n).term, self.coerce(d, ty, n).term), ty)

    def m_dict_setdefault(self, v, t, n):
        if self.mutable(v.ty.val):
            self.err(n, "setdefault() would create an alias of a mutable value; use it as d.setdefault(k, []).append(x), or test `k not in d`")
        self.one(n, 2)
        k, d = self.ev_as(n.args[0], v.ty.key).term, self.ev_as(n.args[1], v.ty.val).term
        has = t.has(v.term, k)
        return self._put(v, z3.If(has, v.term, t.upd(v.term, k, d)), n, V(z3.If(has, t.get(v.term, k), d), v.ty.val))

    def m_dict_update(self, v, t, n):
        if self.mutable(v.ty.val):
            self.err(n, "update() would create aliases of the mutable values; copy them one by one")
        return self._put(v, self.w.merged(v.ty)(v.term, self.ev_as(self.one(n), v.ty).term), n)

    def m_set_update(self, v, t, n):
        xs = self.ev(self.one(n), v.ty)
        other = self.w.set_of_list(v.ty.elem)(self.coerce(xs, ListT(v.ty.elem), n).term) if isinstance(xs.ty, ListT) else self.coerce(xs, v.ty, n).term
        return self._put(v, t.union(v.term, other), n)

    def m_dict_pop(self, v, t, n):
        k = self.ev_as(self.one(n), v.ty.key).term
        self.fails("KeyError", z3.Not(t.has(v.term, k)), t.has(v.term, k), "the key may not be in the dict", n)
        return self._put(v, t.rem(v.term, k), n, V(t.get(v.term, k), v.ty.val))

    def _fix(self, v, t, n, at_end):
        p = self.ev_as(self.one(n), STR).term
        a, b = t.len(p), t.len(v.term)
        s = t.slice(v.term, b - a, b) if at_end else t.slice(v.term, num(0), a)
        return V(z3.And(a <= b, t.ext_eq(s, p)), BOOL)

    def m_str_startswith(self, v, t, n):
        return self._fix(v, t, n, False)

    def m_str_endswith(self, v, t, n):
        return self._fix(v, t, n, True)

    # ------------------------------------------------------------ patterns (match)
    def pattern(self, p, v):
        """-> (condition for the pattern to match, [(name, value)])"""
        w = self.w
        if isinstance(p, ast.MatchAs):
            c, binds = self.pattern(p.pattern, v) if p.pattern else (TRUE, [])
            if p.name:
                if isinstance(p.pattern, ast.MatchClass) and isinstance(v.ty, UnionT):
                    v = self._step(v, ("proj", self.type_of(p.pattern.cls)))
                binds = [*binds, (p.name, v)]
            return c, binds
        if isinstance(p, (ast.MatchValue, ast.MatchSingleton)):
            r = self.ev(p.value) if isinstance(p, ast.MatchValue) else self.ev_Constant(ast.copy_location(ast.Constant(p.value), p), None)
            if isinstance(p, ast.MatchSingleton) and p.value is not None:
                self.err(p, "matching True/False is not supported; use if")
            return self.compare(ast.Eq(), v, r, p), []
        if isinstance(p, ast.MatchOr):
            rs = [self.pattern(q, v) for q in p.patterns]
            if any(b for _, b in rs):
                self.err(p, "names cannot be captured inside `|` patterns")
            return z3.Or(*[c for c, _ in rs]), []
        if isinstance(p, ast.MatchSequence) and isinstance(v.ty, TupleT) and len(p.patterns) == len(v.ty.elems):
            rs = [self.pattern(q, self._step(v, ("field", i))) for i, q in enumerate(p.patterns)]
            return And(*[c for c, _ in rs]), [b for _, bs in rs for b in bs]
        if isinstance(p, ast.MatchClass):
            t = self.type_of(p.cls)
            if not isinstance(t, ClassT):
                self.err(p, "only dataclasses can be matched")
            if v.ty == t:
                c = TRUE
            elif isinstance(v.ty, UnionT) and t in v.ty.members:
                c, v = w.is_member(v.ty, v.term, t), self._step(v, ("proj", t))
            else:
                self.err(p, f"a value of type {v.ty} is never a {t}")
            names = [f for f, _ in w.classes[t.name].fields]
            if p.patterns and w.classes[t.name].plain:
                self.err(p, f"{t} is not a dataclass, so its fields have to be named in a pattern, as in {t}(x=...)")
            if len(p.patterns) > len(names) or set(p.kwd_attrs) - set(names):
                self.err(p, f"pattern does not fit the fields of {t}")
            conds, binds = [c], []
            for f, q in [*zip(names, p.patterns), *zip(p.kwd_attrs, p.kwd_patterns)]:
                c, b = self.pattern(q, self._step(v, ("field", names.index(f))))
                conds.append(c)
                binds += b
            return And(*conds), binds
        self.err(p, "unsupported pattern")

    # ------------------------------------------------------------ statements
    def block(self, stmts):
        for s in stmts:
            if not self.st.alive:
                return
            f = getattr(self, "st_" + type(s).__name__, None)
            if f is None:
                self.err(s, f"unsupported statement: {type(s).__name__}")
            f(s)

    def rhs(self, node, want=None):
        """The right-hand side of a statement: the only place where a call may mutate."""
        with self.setting(allow_mut=node):
            return self.ev(node, want)

    def st_Pass(self, s):
        pass

    def bind_name(self, name, v, node, ghost=None):
        ghost = self.ghost if ghost is None else ghost
        old = self.st.env.get(name)
        if name in self.var_types:
            v = self.coerce(v, self.var_types[name], node)
        elif has_unknown(v.ty):
            self.err(node, f"cannot tell the element type of `{name}`; annotate it, e.g. `{name}: list[int] = []`")
        if old and old.ghost != ghost:
            self.err(node, f"`{name}` is {'a ghost' if old.ghost else 'a real'} variable; use a different name for {'real' if old.ghost else 'ghost'} values")
        if old and old.fixed:
            self.err(node, f"`{name}` is listed in modifies(...), so it must be changed in place (e.g. {name}.append), not replaced")
        borrow = None
        if not ghost and self.mutable(v.ty) and v.place is not None:
            b = self.bind_of(v.place.root, node)
            if v.place.steps or b.borrow or b.fixed or v.place.root in self.locks:
                borrow = b.borrow or v.place.root
            else:
                v = self.consume(v, node)
        if borrow == name:
            self.err(node, f"`{name}` would become an alias of part of its own old value; use a new name or a copy")
        self.var_types[name] = v.ty
        self.st.env[name] = Bind(V(self.ssa(v.term, v.ty, name), v.ty), ghost, borrow=borrow)
        self.write(name)

    def assign(self, target, v, node):
        if isinstance(target, ast.Name):
            return self.bind_name(target.id, v, node)
        if isinstance(target, (ast.Tuple, ast.List)):
            if not isinstance(v.ty, TupleT) or len(v.ty.elems) != len(target.elts):
                self.err(target, f"cannot unpack a value of type {v.ty} into {len(target.elts)} names")
            for i, t in enumerate(target.elts):
                self.assign(t, self._step(v, ("field", i)), node)
            return
        if self.ghost:
            self.err(target, "specification and proof code cannot modify values")
        if isinstance(target, ast.Subscript):
            c = self.unwrap(self.ev(target.value), target, (ListT, DictT, CounterT))
            if isinstance(c.ty, (DictT, CounterT)):
                k = self.ev_as(target.slice, c.ty.key).term
                step, ty = ("key", k), c.ty.val
            elif isinstance(c.ty, ListT) and not isinstance(target.slice, ast.Slice) and c.term is not None:
                i = self.index(c, target.slice)
                self.in_range(i, self.w.th(c.ty).len(c.term), target.slice, "index may be out of range (pyverus requires 0 <= index < len)", target)
                step, ty = ("idx", i), c.ty.elem
            else:
                self.err(target, f"cannot assign to an item of {c.ty} this way")
            p = c.place and Place(c.place.root, (*c.place.steps, step))
        elif isinstance(target, ast.Attribute):
            loc = self.ev(target)
            p, ty = loc.place, loc.ty
            step = p and p.steps[-1]
            obj = self.ev(target.value)
            for m in obj.ty.members if isinstance(obj.ty, UnionT) else (obj.ty,):
                if isinstance(m, ClassT) and self.w.classes[m.name].frozen:
                    self.err(target, f"{m} is a frozen dataclass; its fields cannot be assigned")
        else:
            self.err(target, "unsupported assignment target")
        if p is None:
            self.err(target, "assignment to a temporary value has no effect")
        x = self.consume(self.coerce(v, ty, node), node).term
        self.mutate(p, x, node)

    def ghost_rhs(self, node):
        """`x = ghost(e)`, `x = choose(lambda ...)`, `x = lemma(...)` -> V, else None"""
        if not isinstance(node, ast.Call) or not isinstance(node.func, ast.Name) or node.func.id in self.locals:
            return None
        f = self.module.lookup(node.func.id)
        if isinstance(f, FuncInfo) and f.mode == "proof":
            with self.in_ghost():
                return self.ev(node)
        k = self.is_builtin_call(node, "ghost", "choose")
        if k is None:
            return None
        with self.in_ghost():
            if k == "ghost":
                return self.ev(self.one(node))
            types = {kw.arg: self.type_of(kw.value) for kw in node.keywords}
            ps = self.params_of_lambda(self.one(node), types)
            if len(ps) != 1:
                self.err(node, "choose takes a lambda with one parameter")
            (p, t), = ps
            b = self.raw(p, t)
            c = self.fresh(p, t, node)
            with self.bound([(p, V(b, t))]):
                body = self.cond(node.args[0].body)
            self.oblige(quantify(False, [b], body), "choose: there may be no such value", node)
            self.assume(z3.substitute(body, (b, c)))
            return V(c, t)

    def st_Assign(self, s):
        g = self.ghost_rhs(s.value)
        if g is not None:
            for t in s.targets:
                if not isinstance(t, ast.Name):
                    self.err(t, "assign ghost values to a plain name")
                self.bind_name(t.id, V(g.term, g.ty), s, ghost=True)
            return
        if len(s.targets) != 1:
            v = self.rhs(s.value)
            if self.mutable(v.ty):
                self.err(s, "a = b = <mutable value> makes two names for one object")
            for t in s.targets:
                self.assign(t, V(v.term, v.ty), s)
            return
        t = s.targets[0]
        want = self.var_types.get(t.id) if isinstance(t, ast.Name) else None
        if isinstance(t, (ast.Subscript, ast.Attribute)) and not has_calls(t):
            with self.setting(dry=self.dry + 1, catching=False):  # just to learn the expected type
                saved, self.st = self.st, self.st.fork()
                try:
                    want = None if isinstance(getattr(t, "slice", None), ast.Slice) else self.ev(t).ty
                finally:
                    self.st = saved
        elif isinstance(t, ast.Tuple) and all(isinstance(e, ast.Name) and e.id in self.var_types for e in t.elts):
            want = TupleT(tuple(self.var_types[e.id] for e in t.elts))
        self.assign(t, self.rhs(s.value, want), s)

    def st_AnnAssign(self, s):
        if isinstance(s.target, ast.Attribute) and self.fn.init and s.value:  # self.x: T = ...
            if self.type_of(s.annotation) != self.ev(s.target).ty:
                self.err(s, f"`{s.target.attr}` already has type {self.ev(s.target).ty}")
            self.st_Assign(ast.copy_location(ast.Assign([s.target], s.value), s))
            return
        if not isinstance(s.target, ast.Name):
            self.err(s, "only plain names can be annotated")
        ty = self.type_of(s.annotation)
        if self.var_types.get(s.target.id, ty) != ty:
            self.err(s, f"`{s.target.id}` already has type {self.var_types[s.target.id]}")
        if s.value is None:
            self.var_types[s.target.id] = ty
            return
        g = self.ghost_rhs(s.value)
        v = self.coerce(g or self.rhs(s.value, ty), ty, s)
        self.var_types[s.target.id] = ty
        self.bind_name(s.target.id, v if g is None else V(v.term, ty), s, ghost=True if g is not None else None)

    def st_AugAssign(self, s):
        cur = self.ev(s.target)
        if isinstance(cur.ty, (ListT, SetT, DictT)):  # in place, visible through every alias
            if isinstance(s.op, ast.Add) and isinstance(cur.ty, ListT):
                self.extend(cur, self.ev_as(s.value, cur.ty), s)
                return
            self.err(s, f"this in-place operator is not supported for {cur.ty}; write x = x | y")
        if has_calls(s.target):
            self.err(s, "the target of this assignment contains a call; store its result in a variable first")
        self.assign(s.target, self.binop(s.op, V(cur.term, cur.ty), self.ev(s.value), s), s)

    def st_Delete(self, s):
        for t in s.targets:
            if not isinstance(t, ast.Subscript) or isinstance(t.slice, ast.Slice):
                self.err(s, "del is only supported for list items and dict keys")
            v = self.ev(t.value)
            th = self.w.th(v.ty) if isinstance(v.ty, (ListT, DictT)) else self.err(t, f"cannot delete from {v.ty}")
            self.ev(t)  # generates the bounds / key obligation
            if isinstance(v.ty, ListT):
                self._put(v, self._cut(th, v.term, self.index(v, t.slice)), s)
            else:
                self._put(v, th.rem(v.term, self.ev_as(t.slice, v.ty.key).term), s)

    def claim(self, node, msg, at=None):
        """Prove each half of an `and` separately, each knowing the earlier ones."""
        with self.in_ghost():
            for c in split_clauses(node):
                self.oblige(self.cond(c), msg, at or c, (self.module, c) if at is not None else None)
                self.note("assert", c)

    def st_Assert(self, s):
        self.claim(s.test, "assertion may not hold")

    def st_Expr(self, s):
        if is_docstring(s):
            return
        n = s.value
        k = self.is_builtin_call(n, *DSL)
        if k == "assume":
            with self.in_ghost():
                self.assume(self.cond(self.one(n)))
                self.note("assume", n.args[0])
            return
        if k == "assert_nonlinear":
            if not n.args:
                self.err(n, "assert_nonlinear(goal, *premises) needs a goal")
            with self.in_ghost():
                goal, ps = self.cond(n.args[0]), []
                for p in n.args[1:]:
                    c = self.cond(p)
                    self.oblige(c, "premise of assert_nonlinear may not hold", p)
                    ps.append(c)
                self.oblige(goal, "assert_nonlinear could not prove this from its premises alone", n.args[0], nonlinear=True, facts=ps)
            return
        if k == "reveal_with_fuel":
            self.one(n, 2)
            f = self.module.lookup(getattr(n.args[0], "id", ""))
            depth = int_literal(n.args[1])
            if not isinstance(f, FuncInfo) or f.mode != "spec" or not f.recursive or not depth or not 0 < depth <= 100:
                self.err(n, "write reveal_with_fuel(recursive_spec_function, depth) with a depth from 1 to 100")
            s_, S = self.fuel_sort()
            for key in f.scc:
                self.default_fuel(key)
                x = self.raw("fuel", INT)
                x = z3.Const(str(x), s_)
                for _ in range(depth):
                    x = S(x)
                self.assume(self.fuel_base["f:" + key] == x)
            return
        if k in ("invariant", "decreases"):
            self.err(n, f"{k}(...) must be at the very start of a loop body")
        if k in ("ghost", "choose") or k in runtime.GHOST_STATEMENTS:
            self.err(n, f"{k}(...) has no effect here")
        if self.ghost_rhs(n) is not None:
            return
        # d.setdefault(k, []).append(x)
        g = n.func.value if isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute) else None
        if isinstance(g, ast.Call) and isinstance(g.func, ast.Attribute) and g.func.attr == "setdefault" and len(g.args) == 2 and not self.ghost:
            d, (k, new) = g.func.value, g.args
            empty = isinstance(new, (ast.List, ast.Dict)) and not getattr(new, "elts", getattr(new, "keys", None)) or isinstance(new, ast.Call) and ast.unparse(new) in ("set()", "list()", "dict()")
            if empty and not has_calls(d) and isinstance(self.ev(d).ty, DictT):
                item = lambda ctx: ast.copy_location(ast.Subscript(d, k, ctx), g)
                absent = ast.copy_location(ast.Compare(k, [ast.NotIn()], [d]), g)
                self.st_If(ast.copy_location(ast.If(absent, [ast.copy_location(ast.Assign([item(ast.Store())], new), g)], []), g))
                n = ast.copy_location(ast.Call(ast.copy_location(ast.Attribute(item(ast.Load()), n.func.attr, ast.Load()), n), n.args, n.keywords), n)
        self.rhs(n)

    def st_With(self, s):
        k = self.is_builtin_call(s.items[0].context_expr, "prove", "ghost_block")
        if k is None or len(s.items) != 1:
            self.err(s, "`with` is only supported for pyverus' prove(...) and ghost_block()")
        call, names = s.items[0].context_expr, s.items[0].optional_vars
        if k == "ghost_block":
            if call.args or names:
                self.err(s, "write `with ghost_block():`")
            with self.setting(ghost=True, no_return=True):
                self.block(s.body)
            return
        goal = self.one(call)
        saved = self.st
        types = dict(self.var_types)
        self.st = saved.fork()
        with self.setting(ghost=True, no_return=True):
            extra = []
            if names is not None:
                if self.is_builtin_call(goal, "forall") is None:
                    self.err(s, "`with prove(...) as x` needs a forall(...)")
                kws = {kw.arg: self.type_of(kw.value) for kw in goal.keywords if kw.arg != "triggers"}
                ps = self.params_of_lambda(goal.args[0], kws)
                tn = names.elts if isinstance(names, ast.Tuple) else [names]
                if len(tn) != len(ps) or not all(isinstance(t, ast.Name) for t in tn):
                    self.err(s, "give one name per variable of the forall")
                body = goal.args[0].body
                ren = []
                for t, (p, ty) in zip(tn, ps):
                    c = V(self.fresh(t.id, ty, s), ty)
                    self.st.env[t.id] = Bind(c, ghost=True)
                    ren.append((p, c))
                # the hypothesis of an implication is available inside the block
                with self.renamed(ren):
                    while self.is_builtin_call(body, "implies") and len(body.args) == 2:
                        self.assume(self.cond(body.args[0]))
                        body = body.args[1]
                self.block(s.body)
                with self.renamed(ren):
                    self.claim(body, "could not prove this for an arbitrary value")
            else:
                self.block(s.body)
                self.claim(goal, "assertion may not hold")
        self.st, self.var_types = saved, types
        with self.in_ghost():
            self.assume(self.cond(goal))

    @contextlib.contextmanager
    def renamed(self, binds):
        saved = dict(self.st.env)
        for p, v in binds:
            self.st.env[p] = Bind(v, ghost=True)
        yield
        self.st.env = saved

    def st_Return(self, s):
        if self.no_return:
            self.err(s, "return is not allowed inside a proof block")
        ret = self.fn.ret
        v = self.rhs(s.value, ret) if s.value else self._none()
        self.jump("return", self.consume(self.coerce(v, ret, s), s), s)

    def do_return(self, v, node):
        v = self.consume(v, node)
        for c in self.fn.ensures:
            env = {n: Bind(self.st.env[n].v if n in self.fn.modifies else self.entry[n].v, ghost=True) for n, _ in self.fn.params}
            with self.scope(self.fn.module, env, self.entry, self.tmap, self.own, True):
                g = self.clause(c, v)
            self.oblige(g, "postcondition may not hold when the function returns here", node, (self.fn.module, c))
        for p in self.fn.modifies:
            self.keep_rules(f"`{p}`", self.st.env[p].v, node)
        self.keep_rules("the result", v, node)
        self.st.alive = False

    def st_Raise(self, s):
        if self.ghost:
            self.err(s, "unsupported raise")
        if s.cause is not None and not isinstance(s.cause, (ast.Name, ast.Constant)):
            self.err(s.cause, "only `from None` and `from name` are supported")
        caught = [f for f in reversed(self.frames) if f["kind"] == "handler"]
        if isinstance(s.cause, ast.Name) and s.cause.id not in [f["name"] for f in caught]:
            self.err(s.cause, "only a caught exception can be used after `from`")
        e = s.exc.func if isinstance(s.exc, ast.Call) else s.exc
        if e is None:
            if not caught:
                self.err(s, "a bare `raise` is only allowed inside an except block")
            exc = caught[0]["exc"]
        elif isinstance(e, ast.Name) and e.id in self.locals and e is s.exc:
            self.bind_of(e.id, e)
            exc = next((f["exc"] for f in caught if f["name"] == e.id), None)
        else:
            exc = self.module.exception(e.id) if isinstance(e, ast.Name) and e.id not in self.locals else None
        if exc is None:
            self.err(s, "unsupported raise: use a built-in exception, or a class with only `pass` that inherits from one")
        if isinstance(s.exc, ast.Call):
            if s.exc.keywords:
                self.err(s, "keyword arguments of exceptions are not supported")
            for a in s.exc.args:
                self.ev(a)
        self.jump("raise", exc, s)

    # -- branching
    def join(self, base, states):
        """Merge the states that reach the same point along different paths."""
        states = [s for s in states if s.alive]
        if not states:
            return State({}, list(base), False)
        if len(states) == 1:
            return states[0]
        n = len(base)
        out = State({}, list(base))
        came = [z3.Bool(str(self.w.fresh("path", BOOL))) for _ in states]
        out.facts.append(z3.Or(*came))
        for c, s in zip(came, states):
            out.facts += [z3.Implies(c, f) for f in s.facts[n:]]
        for name in states[0].env:
            bs = [s.env.get(name) for s in states]
            if None in bs:
                continue
            b = replace(bs[0])
            b.dead = next((x.dead for x in bs if x.dead), None)
            if len({x.borrow for x in bs}) > 1 and not b.dead:
                b.dead = "it aliases another object on some paths but not on others"
            if len({x.ghost for x in bs}) > 1:
                b.dead = "it is a ghost variable on some paths only"
            if any(not x.v.term.eq(b.v.term) for x in bs) and not b.dead:
                t = self.w.fresh(name, b.v.ty)
                for c, x in zip(came, bs):
                    out.facts.append(z3.Implies(c, t == x.v.term))
                b.v = V(t, b.v.ty)
            out.env[name] = b
        return out

    def st_If(self, s):
        c = self.cond(s.test)
        base = self.st
        self.st = base.fork(c)
        self.note("if", s.test)
        self.block(s.body)
        a, self.st = self.st, base.fork(z3.Not(c))
        self.note("not", s.test)
        self.block(s.orelse)
        self.st = self.join(base.facts, [a, self.st])

    def st_Match(self, s):
        subj = self.ev(s.subject)
        if subj.place is None and self.mutable(subj.ty):
            self.err(s.subject, "store the matched value in a variable first")
        base, outs = self.st.facts, []
        for case in s.cases:
            c, binds = self.pattern(case.pattern, subj)
            rest = self.st
            self.st = rest.fork(c)
            for name, v in binds:
                self.bind_name(name, v, case.pattern)
            if case.guard:
                g = self.cond(case.guard)
                self.st.facts.append(g)
                c = And(c, g)
            self.block(case.body)
            outs.append(self.st)
            self.st = rest.fork(z3.Not(c))
        self.st = self.join(base, [*outs, self.st])

    # -- loops
    def _jump(self, s):
        if self.no_return:
            self.err(s, "break and continue are not allowed inside proof blocks")

    def st_Break(self, s):
        self._jump(s)
        self.jump("break", None, s)

    def st_Continue(self, s):
        self._jump(s)
        self.jump("continue", None, s)

    def loop_header(self, s):
        invs, dec, body = [], None, list(s.body)
        while body:
            k = self.is_builtin_call(body[0].value, "invariant", "decreases") if isinstance(body[0], ast.Expr) else None
            if k is None:
                break
            call = body.pop(0).value
            if k == "invariant":
                invs += [c for a in call.args for c in lambda_clauses(a)]
            else:
                dec = call.args
        return invs, dec, body

    def st_While(self, s):
        self.loop(s, None)

    def st_For(self, s):
        it = self.iterate(s.iter)
        self.loop(s, it)

    def loop(self, s, it):
        """
        Standard reasoning about loops: (1) invariants hold on entry; (2) forget everything
        the body may change and assume only the invariants; (3) show that one iteration
        re-establishes them; (4) after the loop, know the invariants and the exit condition.
        """
        w = self.w
        if self.no_return:
            self.err(s, "loops are not allowed inside proof blocks; use a recursive @proof function")
        invs, dec, body = self.loop_header(s)
        if it is not None and dec is not None:
            self.err(s, "for loops always terminate; decreases(...) is only for while loops")
        if it is None and dec is None and not self.fn.partial:
            self.err(s, "a while loop needs `decreases(...)` to show that it terminates (or use @verify(partial=True))")
        seq = it is not None and it.kind == "seq"
        targets = [n.id for n in ast.walk(s.target) if isinstance(n, ast.Name)] if it else []
        roots = [r for r in (it.root if isinstance(it.root, tuple) else (it.root,)) if r] if it else []
        for t in targets:
            b = self.st.env.get(t)
            if b and (b.fixed or b.ghost != self.ghost):
                self.err(s.target, f"`{t}` cannot be a loop variable here")

        def check(h, msg, node):
            for c in invs:
                with self.in_ghost():
                    self.oblige(self.inv(c, s, it, h, targets), msg, node, (self.module, c))

        h = None if it is None else it.h0 if seq else w.th(it.keys.ty).empty
        check(h, "loop invariant may not hold before the loop", s)

        entry = self.st
        dead: dict = {}

        def head(havoc):
            """The state at the top of an arbitrary iteration."""
            self.st = entry.fork()
            for n, why in dead.items():
                self.st.env[n].dead = why
            for n in sorted(havoc):
                b = self.st.env.get(n)
                if b and not b.dead:
                    b.v = V(w.fresh(n, b.v.ty), b.v.ty)
            hh = None
            if seq:
                hh = w.fresh(targets[0] if it.is_range and targets else "iteration", INT)
                self.assume(z3.And(it.h0 <= hh, hh <= it.hn))
            elif it is not None:
                hh = w.fresh("seen", it.keys.ty)
                self.assume(w.th(it.keys.ty).sub(hh, it.keys.term))
            for c in invs:
                with self.in_ghost():
                    self.assume(self.inv(c, s, it, hh, targets))
                    self.note("invariant", c, skip=targets)
            return hh

        def iteration(hh):
            """Run the body once from the head state; returns the state in which the loop test failed."""
            frame = {"kind": "loop", "break": [], "continue": []}
            self.frames.append(frame)
            nlocks = len(self.locks)
            try:
                if it is None:
                    c = self.cond(s.test)
                    here = self.st
                    exit_ = self.st = here.fork(z3.Not(c))
                    self.note("loop ended, so not", s.test)
                    self.st = here
                    self.st.facts.append(c)
                    self.note("while", s.test)
                    m0 = self.measures(dec) if dec else None
                    nxt = None
                elif seq:
                    exit_ = self.st.fork(hh == it.hn)
                    self.st.facts.append(hh < it.hn)
                    elem, nxt = it.at(hh), hh + 1
                else:
                    t = w.th(it.keys.ty)
                    exit_ = self.st.fork(hh == it.keys.term)
                    x = w.fresh("elem", it.keys.ty.elem)
                    self.st.facts += [t.has(it.keys.term, x), z3.Not(t.has(hh, x))]
                    elem, nxt = it.at(x), t.add(hh, x)
                self.locks.extend(roots)
                if it is not None:
                    self.assign_struct(s.target, elem, s)
                self.block(body)
                if self.st.alive:
                    frame["continue"].append(self.st)
                ends = frame["continue"]
                for e in ends:
                    self.st = e
                    check(nxt, "loop invariant may not hold after an iteration", s)
                    if dec:
                        self.oblige(self.decreases_to(m0, self.measures(dec)), "cannot show that the loop terminates: the `decreases` value may not get smaller", s, (self.module, dec[0]))
                return exit_, frame["break"], ends
            finally:
                del self.locks[nlocks:]
                self.frames.pop()

        # Dry runs find out which variables the body changes, and which it gives away.
        types = dict(self.var_types)
        self.writes.append(set())
        self.dry += 1
        # exceptions followed during a dry run are not real: forget them afterwards
        real = [(f, k, len(f[k])) for f in self.frames for k in ("caught", "pending", "break", "continue") if k in f]
        try:
            while True:
                _, _, ends = iteration(head(self.writes[-1]))
                new = {}
                for e in ends:
                    for n, b in e.env.items():
                        if n not in entry.env or entry.env[n].dead or n in dead or n in targets:
                            continue
                        if b.dead or b.borrow != entry.env[n].borrow:
                            new[n] = b.dead or f"it became an alias of part of `{b.borrow}`"
                if not new:
                    break
                dead.update({n: why + " in an earlier iteration of this loop" for n, why in new.items()})
        finally:
            self.dry -= 1
            changed = self.writes.pop()
            for f, k, size in real:
                del f[k][size:]
        self.var_types = types
        for n in changed:
            self.write(n)
        base = entry.facts
        exit_, breaks, _ = iteration(head(changed))
        self.st = exit_
        self.block(s.orelse)
        outs = [self.st, *breaks]
        for o in outs:
            for t in targets:
                if t in o.env:
                    o.env[t].dead = "pyverus does not track a loop variable after its loop; copy it to another variable before leaving"
        self.st = self.join(base, outs)

    def assign_struct(self, target, s, node):
        if isinstance(s, V):
            return self.assign(target, s, node)
        if isinstance(target, ast.Name):
            return self.assign(target, self.pack(s, target), node)
        if not isinstance(target, (ast.Tuple, ast.List)) or len(target.elts) != len(s):
            self.err(target, f"expected {len(s)} loop variables")
        for t, x in zip(target.elts, s):
            self.assign_struct(t, x, node)

    def inv(self, c, s, it, h, targets):
        """Evaluate a loop invariant at the top of the loop.

        In `for i in range(...)`, `i` means the *next* value to be processed. In every for loop,
        `lambda k: ...` receives the number of finished iterations (for sets and dicts: the set
        of keys already seen)."""
        saved = dict(self.st.env)
        try:
            for t in targets:
                self.st.env.pop(t, None)
            if it is not None and it.is_range and isinstance(s.target, ast.Name):
                self.st.env[s.target.id] = Bind(V(h, INT), ghost=True)
            elif it is not None:
                for t in targets:
                    self.st.env[t] = Bind(V(None, INT), dead="the invariant is checked between iterations; use `lambda k: ...` and index with k")
            if isinstance(c, ast.Lambda):
                if it is None:
                    self.err(c, "invariants of while loops are plain conditions")
                (p, _), *more = self.params_of_lambda(c)
                if more:
                    self.err(c, "the invariant's lambda takes one parameter")
                if it.kind == "seq":
                    k = V(h if z3.is_int_value(it.h0) and it.h0.as_long() == 0 else h - it.h0, INT)
                else:
                    k = V(h, it.keys.ty)
                self.st.env[p] = Bind(k, ghost=True)
                return self.cond(c.body)
            return self.cond(c)
        finally:
            self.st.env = saved

    # ------------------------------------------------------------ entry point
    def run(self):
        self.enter()
        f = self.fn
        if f.mode == "spec":
            if f.recursive and f.decreases:
                self.measure = self.measures(f.decreases)
            with self.setting(binders=1):
                self.spec_body(f, f.ret)
            return
        if f.trusted:
            # The body is not looked at, but the contract must still make sense.
            with self.setting(dry=1):
                for p in f.modifies:
                    self.st.env[p].v = V(self.w.fresh(p, dict(f.params)[p]), dict(f.params)[p])
                self.do_return(V(self.w.fresh("result", f.ret), f.ret), f.node)
            return
        if f.decreases is not None:
            self.measure = self.measures(f.decreases)
        self.block(f.body)
        if self.st.alive:
            end = f.body[-1] if f.body else f.node
            if f.ret == NONE:
                self.do_return(self._none(), end)
            else:
                self.oblige(FALSE, "the function may end here without returning a value", end)

    def compare_outcomes(self):
        """Instead of the body: do any two outcomes that keep the contract have to be equal?
        If this is proved, the contract says exactly what the function computes."""
        self.enter()
        f, outs = self.fn, []
        for _ in range(2):
            env = {n: Bind(V(self.w.fresh(n, t), t) if n in f.modifies else self.entry[n].v, ghost=True) for n, t in f.params}
            r = self._none() if f.ret == NONE else V(self.w.fresh("result", f.ret), f.ret)
            for c in f.ensures:
                with self.scope(f.module, env, self.entry, self.tmap, self.own, True):
                    fact = self.clause(c, r)
                self.assume(fact)
            for x in [r, *(env[n].v for n in f.modifies)]:
                self.know_rules("result", x)
            outs.append([r, *(env[n].v for n in f.modifies)])
        with self.setting(ghost=True):
            for a, b in zip(*outs):
                self.oblige(self.compare(ast.Eq(), a, b, f.node), "two different outcomes may both keep the contract", f.node)

    def enter(self):
        """The state at the start of the function."""
        f = self.fn
        self.locals = {n.id for s in f.body for n in ast.walk(s) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
        self.locals |= {n.name for s in f.body for n in ast.walk(s) if isinstance(n, (ast.MatchAs, ast.ExceptHandler)) and n.name}
        for p, t in f.params:
            self.var_types[p] = t
            v = V(self.w.fresh(p, t), t)
            mod = p in f.modifies
            self.st.env[p] = Bind(v, ghost=f.mode != "exec", borrow="<caller>" if self.mutable(t) and not mod and f.mode == "exec" else None, fixed=mod)
        self.entry = {n: replace(b, ghost=True) for n, b in self.st.env.items()}
        if f.mode == "spec":
            return
        with self.setting(contract=True, entry={}, ghost=True):
            for c in f.requires:
                self.assume(self.cond(c))
                self.note("requires", c)
        if f.mode == "exec":
            for p, t in f.params:
                if not (f.init and p == f.params[0][0]):
                    self.know_rules(p, self.st.env[p].v)
        self.pre_facts = list(self.st.facts)


def ret_of_init(f):
    return ClassT(f.cls.name)


def has_calls(node):
    return any(isinstance(x, ast.Call) for x in ast.walk(node))


def type_vars(t):
    if isinstance(t, VarT):
        return {t.name}
    parts = (t.elem,) if isinstance(t, (ListT, SetT, DequeT, CounterT)) else (t.key, t.val) if isinstance(t, DictT) else t.elems if isinstance(t, TupleT) else t.members if isinstance(t, UnionT) else ()
    return set().union(*map(type_vars, parts)) if parts else set()


def has_var(t):
    return bool(type_vars(t))


_prelude = None


def prelude():
    global _prelude
    if _prelude is None:
        _prelude = Module(Path(__file__).parent / "prelude.py", "pyverus.prelude")
    return _prelude
