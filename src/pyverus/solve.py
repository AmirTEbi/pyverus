"""Hands the proof obligations of one function to Z3 and collects the outcome."""
from __future__ import annotations

import ast
import time
from dataclasses import dataclass, field

import z3

from .frontend import FuncInfo, Unsupported
from .typesys import *
from .vcgen import Obligation, Verifier


@dataclass
class Diagnostic:
    kind: str  # error | timeout | unsupported | warning
    msg: str
    path: str
    line: int
    col: int
    end_col: int
    source: str
    note: tuple | None = None  # (message, path, line, col, end_col, source)
    values: list = field(default_factory=list)  # possible counterexample [(name, text)]
    known: list = field(default_factory=list)  # clauses known to hold there [(label, text, line)]


@dataclass
class Result:
    name: str
    mode: str
    path: str
    ok: bool
    obligations: int
    seconds: float
    diagnostics: list
    trusted: bool = False
    assumes: int = 0
    partial: bool = False
    empty: bool = False  # the requirements contradict each other


def location(module, node):
    line = getattr(node, "lineno", 1)
    lines = module.source.splitlines()
    text = lines[line - 1] if 0 < line <= len(lines) else ""
    col = len(text.encode()[: getattr(node, "col_offset", 0)].decode(errors="ignore"))
    end = getattr(node, "end_col_offset", None)
    same = getattr(node, "end_lineno", line) == line and end
    end_col = len(text.encode()[:end].decode(errors="ignore")) if same else len(text)
    return str(module.path), line, col, max(end_col, col + 1), text


def code(module, node):
    if isinstance(node, ast.Name):  # may be made up, with the position of something larger
        return node.id
    return " ".join((ast.get_source_segment(module.source, node) or ast.unparse(node)).split())


def unsupported(e: Unsupported, module) -> Diagnostic:
    return Diagnostic("unsupported", e.msg, *location(e.module or module, e.node))


def show(model, world, v, depth=0) -> str:
    """Render a Z3 value the way Python would print it."""
    ev = lambda t: model.eval(t, model_completion=True)
    ty = v.ty
    if ty == INT:
        return str(ev(v.term))
    if ty == BOOL:
        return str(z3.is_true(ev(v.term)))
    if ty == NONE:
        return "None"
    from .vcgen import V

    if depth > 3:
        return "..."
    if isinstance(ty, DequeT):
        return f"deque({show(model, world, V(v.term, ty.rep), depth)})"
    if ty == STR or isinstance(ty, ListT):
        t = world.th(ty)
        n = ev(t.len(v.term))
        n = n.as_long() if z3.is_int_value(n) else 0
        k = min(max(n, 0), 8)
        if ty == STR:
            codes = [ev(t.idx(v.term, z3.IntVal(i))).as_long() for i in range(k)]
            return repr("".join(chr(c) if 32 <= c < 0xD800 else "?" for c in codes)) + ("..." if n > k else "")
        items = [show(model, world, V(t.idx(v.term, z3.IntVal(i)), ty.elem), depth + 1) for i in range(k)]
        return "[" + ", ".join(items) + (f", ... ({n} items)" if n > k else "") + "]"
    if isinstance(ty, TupleT):
        return "(" + ", ".join(show(model, world, V(world.field(ty, v.term, i), t), depth + 1) for i, t in enumerate(ty.elems)) + ")"
    if isinstance(ty, ClassT):
        fs = world.classes[ty.name].fields
        return ty.name + "(" + ", ".join(f"{f}={show(model, world, V(world.field(ty, v.term, i), t), depth + 1)}" for i, (f, t) in enumerate(fs)) + ")"
    if isinstance(ty, UnionT):
        for m in ty.members:
            if z3.is_true(ev(world.is_member(ty, v.term, m))):
                return show(model, world, V(world.project(ty, v.term, m), m), depth)
    if isinstance(ty, (SetT, DictT, CounterT)):
        return f"<{ty} with {ev(world.th(ty).len(v.term))} item(s)>"
    return f"<some {ty}>"


def make_solver(axioms, timeout_ms, nonlinear=False):
    s = z3.SimpleSolver()
    # As in Verus: rely on triggers only, no model-based quantifier instantiation.
    s.set("mbqi", False)
    s.set("auto_config", False)
    s.set("arith.nl", nonlinear)
    s.set("timeout", timeout_ms)
    s.set("random_seed", 0)
    for _, a in axioms:
        s.add(a)
    return s


def verify_function(fn: FuncInfo, timeout: float = 10.0, smt_dir=None) -> Result:
    try:
        return _verify(fn, timeout, smt_dir)
    except Exception as e:  # a bug in pyverus must never look like a success
        d = Diagnostic("unsupported", f"internal error in pyverus ({type(e).__name__}: {e}); this function was NOT verified", *location(fn.module, fn.node))
        return Result(fn.name, fn.mode, str(fn.module.path), False, 0, 0.0, [d], trusted=fn.trusted)


def _verify(fn, timeout, smt_dir) -> Result:
    start = time.time()
    ms = int(timeout * 1000)
    v = Verifier(fn)
    res = Result(fn.name, fn.mode, str(fn.module.path), False, 0, 0.0, [], trusted=fn.trusted, partial=fn.partial)
    res.assumes = count_assumes(fn)
    try:
        v.run()
    except Unsupported as e:
        res.diagnostics.append(unsupported(e, fn.module))
        res.seconds = time.time() - start
        return res
    except ValueError as e:  # e.g. an infinitely large type
        res.diagnostics.append(Diagnostic("unsupported", str(e), *location(fn.module, fn.node)))
        res.seconds = time.time() - start
        return res
    res.obligations = len(v.obs)
    # Products of variables are opaque at first, as in Verus: it is faster and more predictable.
    # What fails is tried again with nonlinear reasoning switched on.
    solver = make_solver(v.w.axioms, ms)
    second = None

    if v.pre_facts:
        solver.push()
        solver.set("timeout", min(ms, 2000))
        solver.add(*v.pre_facts)
        if solver.check() == z3.unsat:
            res.empty = True
            res.diagnostics.append(
                Diagnostic("warning", f"the requirements of {fn.name} contradict each other: it can never be called, and anything about it can be proved", *location(fn.module, fn.node))
            )
        solver.set("timeout", ms)
        solver.pop()

    seen = set()
    for i, o in enumerate(v.obs):
        d = check_one(o, solver, v, ms, f"{smt_dir}/{fn.name}.{i}.smt2" if smt_dir else None)
        if d and not o.nonlinear:
            second = second or make_solver(v.w.axioms, ms, nonlinear=True)
            d2 = check_one(o, second, v, ms, None)
            d = d2 if d2 is None or d2.kind == "error" else d
        if d and (key := (d.msg, d.line, d.col, d.note and d.note[1:4])) not in seen:
            seen.add(key)
            res.diagnostics.append(d)
    if any(d.kind in ("error", "timeout") for d in res.diagnostics):
        for m, node, text in {id(h[1]): h for h in v.hints}.values():
            res.diagnostics.append(Diagnostic("warning", text, *location(m, node)))
    res.ok = not any(d.kind != "warning" for d in res.diagnostics)
    res.seconds = time.time() - start
    return res


def small(world, watch, size, number):
    """Facts that make a counterexample easy to read: short lists and small numbers."""
    out = []

    def go(ty, x):
        if ty == INT and number:
            out.append(z3.And(x >= -number, x <= number))
        elif ty == STR or isinstance(ty, (ListT, SetT, DictT, DequeT, CounterT)):
            t = world.th(ty)
            out.append(t.len(x) <= size)
            if isinstance(ty, (ListT, DequeT)) and ty.elem == INT and number:
                out.extend(z3.And(t.idx(x, i) >= -number, t.idx(x, i) <= number) for i in range(size))
        elif isinstance(ty, (TupleT, ClassT)) and not world._recursive(ty):
            for i, (_, t) in enumerate(world._parts(ty)[0][1]):
                go(t, world.field(ty, x, i))

    for _, v in watch:
        if v.term is not None:
            go(v.ty, v.term)
    return out


def check_one(o: Obligation, solver, v, ms, smt_file, explain=True):
    if o.nonlinear:
        solver = z3.Solver()
        solver.set("timeout", ms)
    solver.push()
    try:
        solver.add(*o.facts, z3.Not(o.goal))
        if smt_file:
            with open(smt_file, "w") as fh:
                fh.write(f"; {o.msg} (line {getattr(o.node, 'lineno', '?')})\n{solver.to_smt2()}")
        r = solver.check()
        if r == z3.unsat:
            return None
        late = r == z3.unknown and any(w in solver.reason_unknown() for w in ("timeout", "canceled", "resource"))
        d = Diagnostic("timeout" if late else "error", o.msg, *location(o.module, o.node))
        if o.clause:
            d.note = ("this is the clause", *location(*o.clause))
        d.known = list(dict.fromkeys((label, code(module, node), node.lineno) for label, module, node in o.known or [] if not o.clause or node is not o.clause[1] or label == "invariant"))
        if not late and explain:
            try:
                m = solver.model()
                solver.set("timeout", min(ms, 500))
                for size, number in ((2, 9), (4, 99), (4, None)):
                    solver.push()
                    solver.add(*small(v.w, o.watch or [], size, number))
                    try:
                        if solver.check() != z3.unsat:  # it still fails, so show this simpler case
                            m = solver.model()
                            break
                    except z3.Z3Exception:
                        pass
                    finally:
                        solver.pop()
                        solver.set("timeout", ms)
                d.values = [(n, show(m, v.w, x)) for n, x in o.watch or []]
            except (z3.Z3Exception, AttributeError):
                pass
        return d
    finally:
        solver.pop()


def count_assumes(fn):
    return sum(1 for n in ast.walk(fn.node) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name)
               and getattr(fn.module.scope.get(n.func.id), "name", "") == "assume")
