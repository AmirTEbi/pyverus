"""The logical theory: how Python values are represented in Z3, and the axioms about them.

Lists, dicts and sets are *uninterpreted* sorts described by quantified axioms, as in
Verus' vstd. Classes, tuples and unions are Z3 datatypes. Every axiom here is trusted, so
tests/test_axioms.py evaluates each one against real Python values.
"""
from __future__ import annotations

import itertools

import z3

from .typesys import *

_world_ids = itertools.count()
UNINTERP = z3.Z3_OP_UNINTERPRETED
_TRANSPARENT = {z3.Z3_OP_DT_ACCESSOR, z3.Z3_OP_DT_CONSTRUCTOR}


def And(*xs):
    xs = [x for x in xs if not z3.is_true(x)]
    return z3.BoolVal(True) if not xs else xs[0] if len(xs) == 1 else z3.And(*xs)


def Implies(a, b):
    return b if z3.is_true(a) else z3.Implies(a, b)


def MultiPattern(*terms):
    """z3.MultiPattern drops its last reference to the terms before it uses them, which corrupts
    memory if nothing else refers to them. Here `terms` keeps them alive during the call."""
    return z3.MultiPattern(*terms)


# ---------------------------------------------------------------- triggers


def _scan(body, vars_):
    """Terms usable as triggers: uninterpreted applications with no arithmetic on bound variables."""
    ids = {v.get_id(): i for i, v in enumerate(vars_)}
    cache = {}
    cands = {}

    def go(e):
        k = e.get_id()
        if k in cache:
            return cache[k]
        if z3.is_quantifier(e):
            # Inside: look for candidates that do not mention the inner variables.
            go(e.body())
            r = (frozenset(), False)
        elif z3.is_var(e):
            r = (frozenset(), False)
        elif k in ids:
            r = (frozenset([ids[k]]), True)
        else:
            kids = [go(c) for c in e.children()]
            vs = frozenset().union(*[v for v, _ in kids]) if kids else frozenset()
            ok = all(o for _, o in kids)
            kind = e.decl().kind()
            if vs and kind != UNINTERP and kind not in _TRANSPARENT:
                ok = False
            if ok and vs and kind == UNINTERP and not e.decl().name().startswith("ext_eq"):
                cands[k] = (e, vs)
            r = (vs, ok)
        cache[k] = r
        return r

    go(body)
    return list(cands.values())


def _size(e):
    return 1 + sum(_size(c) for c in e.children())


def _contains(big, small):
    return big.get_id() == small.get_id() or any(_contains(c, small) for c in big.children())


def pick_triggers(vars_, body):
    cands = _scan(body, vars_)
    need = frozenset(range(len(vars_)))
    full = [e for e, vs in cands if vs == need]
    if full:
        minimal = [e for e in full if not any(o is not e and _contains(e, o) for o in full)]
        minimal.sort(key=_size)
        return minimal[:4]
    chosen, covered = [], frozenset()
    for e, vs in sorted(cands, key=lambda c: (-len(c[1]), _size(c[0]))):
        if vs - covered:
            chosen.append(e)
            covered |= vs
    return [MultiPattern(*chosen)] if covered == need else []


def quantify(is_forall, vars_, body, patterns=None):
    if patterns is None:
        patterns = pick_triggers(vars_, body)
    q = z3.ForAll if is_forall else z3.Exists
    return q(list(vars_), body, patterns=patterns)


# ---------------------------------------------------------------- the world


class Theory:
    """Functions belonging to one type, reached as attributes (e.g. `t.len(xs)`)."""

    def __init__(self, ty, sort):
        self.ty, self.sort = ty, sort


class World:
    """Sorts, functions and axioms, created on demand for one verification task."""

    def __init__(self, classes: dict):
        self.classes = classes  # name -> ClassInfo with .fields: list[(name, Ty)]
        self.tag = next(_world_ids)
        self.sorts: dict = {}
        self.theories: dict = {}
        self.axioms: list = []  # (name, formula)
        self.dt: dict = {}
        self._rank: dict = {}
        self._lits: dict = {}
        self._n = itertools.count()

    # -- helpers
    def name(self, s):
        return f"{s}!w{self.tag}"

    def fresh(self, name, ty):
        return z3.Const(f"{name}!{next(self._n)}!w{self.tag}", self.sort(ty))

    def fn(self, op, ty, *sig):
        return z3.Function(self.name(f"{op}<{ty}>"), *sig)

    def ax(self, name, vars_, body, *patterns):
        self.axioms.append((name, z3.ForAll(list(vars_), body, patterns=list(patterns)) if vars_ else body))

    # -- sorts
    def sort(self, ty: Ty):
        if ty == INT:
            return z3.IntSort()
        if ty == BOOL:
            return z3.BoolSort()
        if ty in self.sorts:
            return self.sorts[ty]
        if isinstance(ty, (DequeT, CounterT)):
            return self.sort(ty.rep)
        if ty == STR or isinstance(ty, (ListT, SetT, DictT, VarT)):
            assert not has_unknown(ty), ty
            s = self.sorts[ty] = z3.DeclareSort(self.name(str(ty)))
            return s
        self._make_datatypes(ty)
        return self.sorts[ty]

    def _parts(self, ty):
        """Constructors of a datatype-like type: [(ctor, [(field, ty)])]."""
        if ty == NONE:
            return [("none", [])]
        if isinstance(ty, TupleT):
            return [("tuple", [(f"_{i}", t) for i, t in enumerate(ty.elems)])]
        if isinstance(ty, ClassT):
            return [("mk", list(self.classes[ty.name].fields))]
        if isinstance(ty, UnionT):
            return [(f"is_{m}", [] if m == NONE else [("val", m)]) for m in ty.members]
        raise AssertionError(ty)

    def _is_dt(self, ty):
        return ty == NONE or isinstance(ty, (TupleT, ClassT, UnionT))

    def _make_datatypes(self, root):
        todo, group = [root], []
        while todo:
            t = todo.pop()
            if t in self.sorts or t in group or not self._is_dt(t):
                continue
            group.append(t)
            for _, fs in self._parts(t):
                todo += [ft for _, ft in fs]
        decls = {t: z3.Datatype(self.name(str(t))) for t in group}
        for t in group:
            for c, fs in self._parts(t):
                decls[t].declare(
                    self.name(f"{c}<{t}>"),
                    *[(self.name(f"{f}<{t}.{c}>"), decls[ft] if ft in decls else self.sort(ft)) for f, ft in fs],
                )
        try:
            made = z3.CreateDatatypes(*decls.values())
        except z3.Z3Exception:
            raise ValueError(f"type {root} has no finite values (it always contains itself)")
        for t, s in zip(decls, made):
            self.sorts[t] = s

    # -- datatypes
    def make(self, ty, args, ctor=0):
        s = self.sort(ty)
        c = s.constructor(ctor)
        return c(*args) if args else c()

    def field(self, ty, term, i, ctor=0):
        s = self.sort(ty)
        if z3.is_app(term) and term.decl().eq(s.constructor(ctor)):
            return term.arg(i)
        return s.accessor(ctor, i)(term)

    def set_field(self, ty, term, i, v):
        n = len(self._parts(ty)[0][1])
        return self.make(ty, [v if j == i else self.field(ty, term, j) for j in range(n)])

    def inject(self, uty: UnionT, member, term):
        i = uty.members.index(member)
        return self.make(uty, [] if member == NONE else [term], i)

    def is_member(self, uty: UnionT, term, member):
        s, i = self.sort(uty), uty.members.index(member)
        if z3.is_app(term) and term.decl().kind() == z3.Z3_OP_DT_CONSTRUCTOR:
            return z3.BoolVal(term.decl().eq(s.constructor(i)))
        return s.recognizer(i)(term)

    def project(self, uty: UnionT, term, member):
        if member == NONE:
            return self.make(NONE, [])
        return self.field(uty, term, 0, uty.members.index(member))

    # -- equality (always means logical equality; list-likes go through ext_eq so that
    #    Z3 knows to compare them element by element)
    def eq(self, ty, a, b):
        if a.eq(b):
            return z3.BoolVal(True)
        if ty == STR:
            ca, cb = self.as_char(a), self.as_char(b)
            if ca is not None and cb is not None:
                return ca == cb
        if ty == STR or isinstance(ty, (ListT, SetT, DictT, DequeT, CounterT)):
            return self.th(ty).ext_eq(a, b)
        if isinstance(ty, TupleT) or (isinstance(ty, ClassT) and not self._recursive(ty)):
            fs = self._parts(ty)[0][1]
            return And(*[self.eq(t, self.field(ty, a, i), self.field(ty, b, i)) for i, (_, t) in enumerate(fs)])
        return a == b

    def _recursive(self, ty):
        seen, todo = set(), [ty]
        while todo:
            t = todo.pop()
            for _, fs in self._parts(t):
                for _, ft in fs:
                    if ft == ty:
                        return True
                    if self._is_dt(ft) and ft not in seen:
                        seen.add(ft)
                        todo.append(ft)
        return False

    # -- rank: a natural number that shrinks when going into a sub-part. Used by `decreases`.
    def rank(self, ty):
        if ty in self._rank:
            return self._rank[ty]
        s = self.sort(ty)
        r = self._rank[ty] = self.fn("rank", ty, s, z3.IntSort())
        x, i = z3.Const("x", s), z3.Int("i")
        self.ax("rank nonneg", [x], r(x) >= 0, r(x))
        if isinstance(ty, ListT) and self._ranked(ty.elem):
            t = self.th(ty)
            self.ax("rank elem", [x, i], Implies(z3.And(0 <= i, i < t.len(x)), self.rank(ty.elem)(t.idx(x, i)) < r(x)), t.idx(x, i))
        elif self._is_dt(ty):
            for c, (_, fs) in enumerate(self._parts(ty)):
                for i_, (_, ft) in enumerate(fs):
                    if self._ranked(ft):
                        acc = s.accessor(c, i_)(x)
                        self.ax("rank field", [x], Implies(s.recognizer(c)(x), self.rank(ft)(acc) < r(x)), acc)
        return r

    def _ranked(self, ty):
        return self._is_dt(ty) and ty != NONE or isinstance(ty, ListT) and self._ranked(ty.elem)

    # -- theories of containers
    def th(self, ty) -> Theory:
        ty = getattr(ty, "rep", ty)
        if ty not in self.theories:
            t = self.theories[ty] = Theory(ty, self.sort(ty))
            if ty == STR or isinstance(ty, ListT):
                self._seq(t, INT if ty == STR else ty.elem)
            elif isinstance(ty, DictT):
                self._map(t, ty.key, ty.val)
            else:
                self._set(t, ty.elem)
        return self.theories[ty]

    def _seq(self, t, ety):
        ty, S, E = t.ty, t.sort, self.sort(ety)
        I, B = z3.IntSort(), z3.BoolSort()
        f = lambda op, *sig: self.fn(op, ty, *sig)
        t.len, t.idx = f("len", S, I), f("idx", S, I, E)
        t.empty = z3.Const(self.name(f"empty<{ty}>"), S)
        t.push, t.upd = f("push", S, E, S), f("upd", S, I, E, S)
        t.cat, t.slice = f("cat", S, S, S), f("slice", S, I, I, S)
        t.ext_eq, t.has, t.pos = f("ext_eq", S, S, B), f("has", S, E, B), f("pos", S, E, I)
        t.count, t.repeat = f("count", S, E, I), f("repeat", E, I, S)
        ln, idx, push, upd, cat, slc, has, pos, count = t.len, t.idx, t.push, t.upd, t.cat, t.slice, t.has, t.pos, t.count
        s, r, w = z3.Consts("s r w", S)
        x, y = z3.Consts("x y", E)
        i, j, a, b, c, d = z3.Ints("i j a b c d")
        MP, A, If = MultiPattern, z3.And, z3.If
        ok = lambda k, q: A(0 <= k, k < ln(q))
        ax = lambda n, *r_: self.ax("seq " + n, *r_)

        ax("len nonneg", [s], ln(s) >= 0, ln(s))
        ax("empty len", [], ln(t.empty) == 0)
        ax("len 0 is empty", [s], Implies(ln(s) == 0, s == t.empty), ln(s))
        # push
        ax("push len", [s, x], ln(push(s, x)) == ln(s) + 1, push(s, x))
        ax("push last", [s, x], idx(push(s, x), ln(s)) == x, push(s, x))
        ax("push idx", [s, x, i], Implies(ok(i, s), idx(push(s, x), i) == idx(s, i)), idx(push(s, x), i), MP(push(s, x), idx(s, i)))
        # update
        ax("upd len", [s, i, x], ln(upd(s, i, x)) == ln(s), upd(s, i, x))
        ax("upd same", [s, i, x], Implies(ok(i, s), idx(upd(s, i, x), i) == x), upd(s, i, x))
        ax("upd other", [s, i, x, j], Implies(A(ok(j, s), i != j), idx(upd(s, i, x), j) == idx(s, j)), idx(upd(s, i, x), j), MP(upd(s, i, x), idx(s, j)))
        # concat
        ax("cat len", [s, r], ln(cat(s, r)) == ln(s) + ln(r), cat(s, r))
        ax("cat idx", [s, r, i], Implies(A(0 <= i, i < ln(s) + ln(r)), idx(cat(s, r), i) == If(i < ln(s), idx(s, i), idx(r, i - ln(s)))), idx(cat(s, r), i))
        ax("cat idx left", [s, r, i], Implies(ok(i, s), idx(cat(s, r), i) == idx(s, i)), MP(cat(s, r), idx(s, i)))
        ax("cat idx right", [s, r, i], Implies(ok(i, r), idx(cat(s, r), ln(s) + i) == idx(r, i)), MP(cat(s, r), idx(r, i)))
        # slice
        rng = A(0 <= a, a <= b, b <= ln(s))
        ax("slice len", [s, a, b], Implies(rng, ln(slc(s, a, b)) == b - a), slc(s, a, b))
        # Outside that range Python shortens the slice; bounds below zero count as zero here
        # (vcgen turns literal negative bounds into len - k, and forbids other negative ones).
        lo, hi = If(a < 0, 0, a), If(b > ln(s), ln(s), b)
        ax("slice len clamped", [s, a, b], Implies(z3.Not(rng), ln(slc(s, a, b)) == If(lo < hi, hi - lo, 0)), slc(s, a, b))
        ax("slice idx", [s, a, b, i], Implies(A(0 <= a, 0 <= i, i < ln(slc(s, a, b))), idx(slc(s, a, b), i) == idx(s, a + i)), idx(slc(s, a, b), i))
        ax("slice idx neg", [s, a, b, i], Implies(A(a < 0, 0 <= i, i < ln(slc(s, a, b))), idx(slc(s, a, b), i) == idx(s, i)), idx(slc(s, a, b), i))
        ax("slice idx back", [s, a, b, j], Implies(A(0 <= a, a <= j, j < b, j < ln(s)), idx(slc(s, a, b), j - a) == idx(s, j)), MP(slc(s, a, b), idx(s, j)))
        ax("slice idx back neg", [s, a, b, j], Implies(A(a < 0, 0 <= j, j < b, j < ln(s)), idx(slc(s, a, b), j) == idx(s, j)), MP(slc(s, a, b), idx(s, j)))
        ax("slice all", [s, a, b], Implies(A(a <= 0, b >= ln(s)), slc(s, a, b) == s), slc(s, a, b))
        ax("slice slice", [s, a, b, c, d], Implies(A(rng, 0 <= c, c <= d, d <= b - a), slc(slc(s, a, b), c, d) == slc(s, a + c, a + d)), slc(slc(s, a, b), c, d))
        ax("slice push", [s, x, a, b], Implies(rng, slc(push(s, x), a, b) == slc(s, a, b)), slc(push(s, x), a, b))
        ax("slice upd", [s, i, x, a, b], Implies(A(rng, z3.Or(i < a, i >= b)), slc(upd(s, i, x), a, b) == slc(s, a, b)), slc(upd(s, i, x), a, b))
        ax("slice cat left", [s, r, a, b], Implies(rng, slc(cat(s, r), a, b) == slc(s, a, b)), slc(cat(s, r), a, b))
        ax("slice cat right", [s, r, a, b], Implies(A(a == ln(s), b == ln(s) + ln(r)), slc(cat(s, r), a, b) == r), slc(cat(s, r), a, b))
        ax("slice step", [s, a, i, j], Implies(A(0 <= a, a <= i, i < ln(s), j == i + 1), slc(s, a, j) == push(slc(s, a, i), idx(s, i))), MP(slc(s, a, i), slc(s, a, j)))
        # extensional equality
        elem_eq = self.eq(ety, idx(s, i), idx(r, i))
        ax("ext_eq is eq", [s, r], t.ext_eq(s, r) == (s == r), t.ext_eq(s, r))
        ax("ext_eq intro", [s, r],
           Implies(A(ln(s) == ln(r), z3.ForAll([i], Implies(ok(i, s), elem_eq), patterns=[idx(s, i), idx(r, i)])), t.ext_eq(s, r)),
           t.ext_eq(s, r))
        # membership; pos is the first position, as in list.index
        ax("has intro", [s, i], Implies(ok(i, s), has(s, idx(s, i))), idx(s, i))
        ax("has elim", [s, x], Implies(has(s, x), A(ok(pos(s, x), s), idx(s, pos(s, x)) == x)), has(s, x))
        ax("pos first", [s, x, j], Implies(A(has(s, x), 0 <= j, j < pos(s, x)), idx(s, j) != x), MP(pos(s, x), idx(s, j)))
        # count (used for "is a permutation of")
        one = lambda p, q: If(p == q, z3.IntVal(1), z3.IntVal(0))
        ax("count nonneg", [s, x], A(count(s, x) >= 0, count(s, x) <= ln(s)), count(s, x))
        ax("count has", [s, x], (count(s, x) > 0) == has(s, x), count(s, x))
        ax("count empty", [x], count(t.empty, x) == 0, count(t.empty, x))
        ax("count push", [s, y, x], count(push(s, y), x) == count(s, x) + one(x, y), count(push(s, y), x))
        ax("count upd", [s, i, y, x], Implies(ok(i, s), count(upd(s, i, y), x) == count(s, x) - one(idx(s, i), x) + one(y, x)), count(upd(s, i, y), x))
        ax("count cat", [s, r, x], count(cat(s, r), x) == count(s, x) + count(r, x), count(cat(s, r), x))
        ax("count split", [s, a, b, c, x],
           Implies(A(0 <= a, a <= b, b <= c, c <= ln(s)), count(slc(s, a, b), x) + count(slc(s, b, c), x) == count(slc(s, a, c), x)),
           MP(count(slc(s, a, b), x), slc(s, b, c)), MP(slc(s, a, b), count(slc(s, b, c), x)))
        ax("count step front", [s, a, b, c, x],
           Implies(A(0 <= a, a < b, b <= ln(s), c == a + 1), count(slc(s, a, b), x) == count(slc(s, c, b), x) + one(idx(s, a), x)),
           MP(count(slc(s, a, b), x), count(slc(s, c, b), x)))
        # repeat: [x] * n
        ax("repeat len", [x, i], ln(t.repeat(x, i)) == If(i < 0, 0, i), t.repeat(x, i))
        ax("repeat idx", [x, i, j], Implies(A(0 <= j, j < i), idx(t.repeat(x, i), j) == x), idx(t.repeat(x, i), j))
        if ty == STR:
            ax("char code", [s, i], Implies(ok(i, s), A(0 <= idx(s, i), idx(s, i) < 0x110000)), idx(s, i))

    def minmax(self, which):
        t = self.th(ListT(INT))
        if not hasattr(t, which):
            m = self.fn(which, t.ty, t.sort, z3.IntSort())
            setattr(t, which, m)
            s, i = z3.Const("s", t.sort), z3.Int("i")
            self.ax(which + " attained", [s], Implies(t.len(s) > 0, t.has(s, m(s))), m(s))
            le = (lambda p, q: p <= q) if which == "max" else (lambda p, q: q <= p)
            self.ax(which + " bound", [s, i], Implies(z3.And(0 <= i, i < t.len(s)), le(t.idx(s, i), m(s))), MultiPattern(m(s), t.idx(s, i)))
        return getattr(t, which)

    def reverse(self, ty):
        """xs[::-1], for lists and strings"""
        t = self.th(ty)
        if not hasattr(t, "rev"):
            S = t.sort
            f = t.rev = self.fn("rev", t.ty, S, S)
            s, i, x = z3.Const("s", S), z3.Int("i"), z3.Const("x", t.idx.range())
            ln, ok, MP = t.len(s), z3.And(0 <= i, i < t.len(s)), MultiPattern
            ax = lambda n, *r: self.ax("rev " + n, *r)
            ax("len", [s], t.len(f(s)) == ln, f(s))
            ax("idx", [s, i], Implies(ok, t.idx(f(s), i) == t.idx(s, ln - 1 - i)), t.idx(f(s), i))
            ax("idx back", [s, i], Implies(ok, t.idx(s, i) == t.idx(f(s), ln - 1 - i)), MP(f(s), t.idx(s, i)))
            ax("has", [s, x], t.has(f(s), x) == t.has(s, x), t.has(f(s), x), MP(f(s), t.has(s, x)))
            ax("count", [s, x], t.count(f(s), x) == t.count(s, x), t.count(f(s), x), MP(f(s), t.count(s, x)))
            ax("twice", [s], f(f(s)) == s, f(f(s)))
        return t.rev

    def counter_of(self, ety):
        """Counter(xs)"""
        lt, m = self.th(ListT(ety)), self.th(DictT(ety, INT))
        if not hasattr(m, "counter"):
            f = m.counter = self.fn("counter", lt.ty, lt.sort, m.sort)
            s, x = z3.Const("s", lt.sort), z3.Const("x", self.sort(ety))
            MP = MultiPattern
            self.ax("counter has", [s, x], m.has(f(s), x) == lt.has(s, x), m.has(f(s), x), MP(f(s), lt.has(s, x)))
            self.ax("counter get", [s, x], Implies(lt.has(s, x), m.get(f(s), x) == lt.count(s, x)), m.get(f(s), x), MP(f(s), lt.count(s, x)))
            self.ax("counter len", [s], m.len(f(s)) == self.th(SetT(ety)).len(self.set_of_list(ety)(s)), f(s))
        return m.counter

    def merged(self, ty):
        """The dict m after m.update(n)"""
        t = self.th(ty)
        if not hasattr(t, "merge"):
            f = t.merge = self.fn("dmerge", t.ty, t.sort, t.sort, t.sort)
            m, n, k = z3.Const("m", t.sort), z3.Const("n", t.sort), z3.Const("k", self.sort(ty.key))
            r, MP = f(m, n), MultiPattern
            self.ax("merge has", [m, n, k], t.has(r, k) == z3.Or(t.has(m, k), t.has(n, k)), t.has(r, k), MP(r, t.has(m, k)), MP(r, t.has(n, k)))
            self.ax("merge get", [m, n, k], Implies(z3.Or(t.has(m, k), t.has(n, k)), t.get(r, k) == z3.If(t.has(n, k), t.get(n, k), t.get(m, k))),
                    t.get(r, k), MP(r, t.get(m, k)), MP(r, t.get(n, k)))
            self.ax("merge len", [m, n], z3.And(t.len(r) >= t.len(m), t.len(r) >= t.len(n), t.len(r) <= t.len(m) + t.len(n)), r)
        return t.merge

    # String methods that are not described completely. The same input always gives the same output,
    # so contracts can name the result; beyond that only the facts below are known.
    def str_method(self, name, *args):
        """name: a str method, or "int" / "isint" for int(s) and whether that works."""
        t, L = self.th(STR), ListT(STR)
        memo = self.__dict__.setdefault("_strfns", {})
        key = (name, len(args))
        if key not in memo:
            S, I, B = t.sort, z3.IntSort(), z3.BoolSort()
            out = B if name.startswith("is") else I if name in ("find", "rfind", "count", "int") else self.sort(L) if name in ("split", "splitlines") else S
            f = memo[key] = z3.Function(self.name(f"str_{name}{len(args)}"), *[a.sort() for a in args], out)
            vs = [z3.Const(f"a{i}", a.sort()) for i, a in enumerate(args)]
            s, r, ln = vs[0], f(*vs), t.len
            ax = lambda n, body, *p: self.ax(f"str {name} {n}", vs, body, *(p or [r]))
            if name.startswith("is") and name != "isascii":
                ax("not empty", Implies(r, ln(s) > 0))
            elif name in ("strip", "lstrip", "rstrip", "removeprefix", "removesuffix"):
                ax("shorter", ln(r) <= ln(s))
            elif name in ("find", "rfind"):
                ax("range", z3.And(r >= -1, Implies(r >= 0, z3.And(r + ln(vs[1]) <= ln(s), t.ext_eq(t.slice(s, r, r + ln(vs[1])), vs[1])))))
            elif name == "count":
                ax("range", z3.And(r >= 0, r <= ln(s) + 1))
            elif name == "split" and len(args) == 2:
                ax("not empty", Implies(ln(vs[1]) > 0, self.th(L).len(r) >= 1))
            elif name == "join":
                l = self.th(L)
                ax("none", Implies(l.len(vs[1]) == 0, r == t.empty))
                ax("one", Implies(l.len(vs[1]) == 1, r == l.idx(vs[1], 0)))
        return memo[key](*args)

    def orderable(self, ty):
        return ty in (INT, BOOL, STR) or isinstance(ty, TupleT) and all(map(self.orderable, ty.elems))

    def less(self, ty, a, b):
        """Python's a < b, for orderable types."""
        if ty == INT:
            return a < b
        if ty == BOOL:
            return z3.And(z3.Not(a), b)
        if ty == STR:
            ca, cb = self.as_char(a), self.as_char(b)
            return ca < cb if ca is not None and cb is not None else self.str_less(a, b)
        r = z3.BoolVal(False)
        for i, t in reversed(list(enumerate(ty.elems))):  # the first difference decides
            x, y = self.field(ty, a, i), self.field(ty, b, i)
            r = z3.Or(self.less(t, x, y), And(self.eq(t, x, y), r))
        return r

    def str_less(self, a, b):
        """Strings are compared at the first position where they differ (or where one ends)."""
        t = self.th(STR)
        if not hasattr(t, "less"):
            S, I = t.sort, z3.IntSort()
            lt, diff = t.less, t.diff = self.fn("strlt", STR, S, S, z3.BoolSort()), self.fn("strdiff", STR, S, S, I)
            p, q = z3.Consts("p q", S)
            j, d = z3.Int("j"), diff(p, q)
            ax = lambda n, *r: self.ax("str " + n, *r)
            ax("less", [p, q], lt(p, q) == z3.And(d < t.len(q), z3.Or(d == t.len(p), t.idx(p, d) < t.idx(q, d))), lt(p, q))
            ax("diff range", [p, q], z3.And(0 <= d, d <= t.len(p), d <= t.len(q)), d)
            ax("diff before", [p, q, j], Implies(z3.And(0 <= j, j < d), t.idx(p, j) == t.idx(q, j)), MultiPattern(d, t.idx(p, j)), MultiPattern(d, t.idx(q, j)))
            ax("diff at", [p, q], Implies(z3.And(d < t.len(p), d < t.len(q)), t.idx(p, d) != t.idx(q, d)), d)
            ax("diff none", [p, q], Implies(z3.And(d == t.len(p), d == t.len(q)), p == q), d)
            ax("diff symmetric", [p, q], d == diff(q, p), d)
        return t.less(a, b)

    def sorted_by(self, ety, xs, elem, kty, key, reverse):
        """sorted(xs, key=lambda elem: key, reverse=reverse), where `key` is a term about the
        constant `elem` and `reverse` a Bool term.

        Each different key gets a function of its own. The other constants in `key` become extra
        arguments of that function, so that it is still correct when they are bound by a quantifier.
        `src` maps positions in the result to positions in xs and `dst` is its inverse. Together
        with the order of the keys, and ties staying in their original order, this describes
        Python's result completely."""
        t = self.th(ListT(ety))
        caps, seen, todo = [], {elem.get_id()}, [key]
        while todo:
            e = todo.pop()
            if e.get_id() in seen:
                continue
            seen.add(e.get_id())
            if z3.is_quantifier(e):
                todo.append(e.body())
            elif z3.is_const(e) and e.decl().kind() == UNINTERP:
                caps.append(e)
            else:
                todo.extend(e.children())
        x = z3.Const(self.name("elem"), elem.sort())
        cs = [z3.Const(self.name(f"cap{i}"), c.sort()) for i, c in enumerate(caps)]
        body = z3.substitute(key, (elem, x), *zip(caps, cs))
        fixed = z3.is_true(reverse) or z3.is_false(reverse)
        rev = reverse if fixed else z3.Const(self.name("rev"), z3.BoolSort())
        if not fixed:
            caps, cs = [*caps, reverse], [*cs, rev]
        memo = self.__dict__.setdefault("_sorts_by", {})
        ident = (ety, kty, str(rev) if fixed else None, body.get_id())
        if ident not in memo:
            k, sig, I = len(memo), [c.sort() for c in cs], z3.IntSort()
            f = self.fn(f"sortby{k}", t.ty, t.sort, *sig, t.sort)
            src_, dst_ = self.fn(f"sortsrc{k}", t.ty, t.sort, *sig, I, I), self.fn(f"sortdst{k}", t.ty, t.sort, *sig, I, I)
            memo[ident] = (f, body)  # keeping `body` alive keeps its id unique
            s, y = z3.Const("s", t.sort), z3.Const("y", elem.sort())
            i, j = z3.Ints("i j")
            r, ln, MP = f(s, *cs), t.len(s), MultiPattern
            src, dst = (lambda a: src_(s, *cs, a)), (lambda a: dst_(s, *cs, a))
            at = lambda a: z3.substitute(body, (x, t.idx(r, a)))
            ordered = lambda lo, hi: z3.And(z3.Not(self.less(kty, hi, lo)), z3.Or(self.less(kty, lo, hi), src(i) < src(j)))
            up, down = ordered(at(i), at(j)), ordered(at(j), at(i))
            ax = lambda n, *a: self.ax(f"sortby{k} {n}", *a)
            ax("len", [s, *cs], t.len(r) == ln, r)
            ax("src", [s, *cs, j], Implies(z3.And(0 <= j, j < ln), z3.And(0 <= src(j), src(j) < ln, t.idx(r, j) == t.idx(s, src(j)))), t.idx(r, j))
            ax("dst", [s, *cs, i], Implies(z3.And(0 <= i, i < ln), z3.And(0 <= dst(i), dst(i) < ln, t.idx(r, dst(i)) == t.idx(s, i))), MP(r, t.idx(s, i)))
            # Outside the list both maps are the identity, so these hold for every position.
            ax("dst src", [s, *cs, j], dst(src(j)) == j, src(j))
            ax("src dst", [s, *cs, i], src(dst(i)) == i, dst(i))
            # A stable sort of a list that is in order already moves nothing. Without this, r == s
            # makes "dst" above produce dst(i), dst(dst(i)), ... without end.
            ax("src same", [s, *cs, j], Implies(r == s, src(j) == j), src(j))
            ax("dst same", [s, *cs, i], Implies(r == s, dst(i) == i), dst(i))
            ax("order", [s, *cs, i, j],
               Implies(z3.And(0 <= i, i < j, j < ln), down if z3.is_true(rev) else up if fixed else z3.If(rev, down, up)),
               MP(t.idx(r, i), t.idx(r, j)))
            ax("count", [s, *cs, y], t.count(r, y) == t.count(s, y), t.count(r, y), MP(r, t.count(s, y)))
            ax("has", [s, *cs, y], t.has(r, y) == t.has(s, y), t.has(r, y), MP(r, t.has(s, y)))
        return memo[ident][0](xs, *caps)

    def _map(self, t, kty, vty):
        ty, M, K, V = t.ty, t.sort, self.sort(kty), self.sort(vty)
        I, B = z3.IntSort(), z3.BoolSort()
        f = lambda op, *sig: self.fn(op, ty, *sig)
        t.len, t.has, t.get = f("dlen", M, I), f("dhas", M, K, B), f("dget", M, K, V)
        t.empty = z3.Const(self.name(f"dempty<{ty}>"), M)
        t.upd, t.rem, t.ext_eq = f("dupd", M, K, V, M), f("drem", M, K, M), f("ext_eq_d", M, M, B)
        m, n = z3.Consts("m n", M)
        k, l = z3.Consts("k l", K)
        v = z3.Const("v", V)
        MP, A, If = MultiPattern, z3.And, z3.If
        ax = lambda nm, *r: self.ax("dict " + nm, *r)
        ax("len nonneg", [m], t.len(m) >= 0, t.len(m))
        ax("len 0 is empty", [m], (t.len(m) == 0) == (m == t.empty), t.len(m))
        ax("empty has", [k], z3.Not(t.has(t.empty, k)), t.has(t.empty, k))
        ax("has len", [m, k], Implies(t.has(m, k), t.len(m) > 0), MP(t.has(m, k), t.len(m)))
        ax("upd has", [m, k, v, l], t.has(t.upd(m, k, v), l) == z3.Or(l == k, t.has(m, l)), t.has(t.upd(m, k, v), l), MP(t.upd(m, k, v), t.has(m, l)))
        ax("upd same", [m, k, v], A(t.has(t.upd(m, k, v), k), t.get(t.upd(m, k, v), k) == v), t.upd(m, k, v))
        ax("upd get", [m, k, v, l], Implies(A(l != k, t.has(m, l)), t.get(t.upd(m, k, v), l) == t.get(m, l)), t.get(t.upd(m, k, v), l), MP(t.upd(m, k, v), t.get(m, l)))
        ax("upd len", [m, k, v], t.len(t.upd(m, k, v)) == t.len(m) + If(t.has(m, k), 0, 1), t.upd(m, k, v))
        ax("rem has", [m, k, l], t.has(t.rem(m, k), l) == A(l != k, t.has(m, l)), t.has(t.rem(m, k), l), MP(t.rem(m, k), t.has(m, l)))
        ax("rem get", [m, k, l], Implies(A(l != k, t.has(m, l)), t.get(t.rem(m, k), l) == t.get(m, l)), t.get(t.rem(m, k), l), MP(t.rem(m, k), t.get(m, l)))
        ax("rem len", [m, k], t.len(t.rem(m, k)) == t.len(m) - If(t.has(m, k), 1, 0), t.rem(m, k))
        ax("ext_eq is eq", [m, n], t.ext_eq(m, n) == (m == n), t.ext_eq(m, n))
        ax("ext_eq intro", [m, n],
           Implies(z3.ForAll([k], A(t.has(m, k) == t.has(n, k), Implies(t.has(m, k), self.eq(vty, t.get(m, k), t.get(n, k)))),
                             patterns=[t.has(m, k), t.has(n, k)]), t.ext_eq(m, n)),
           t.ext_eq(m, n))

    def _set(self, t, ety):
        ty, S, E = t.ty, t.sort, self.sort(ety)
        I, B = z3.IntSort(), z3.BoolSort()
        f = lambda op, *sig: self.fn(op, ty, *sig)
        t.len, t.has = f("slen", S, I), f("shas", S, E, B)
        t.empty = z3.Const(self.name(f"sempty<{ty}>"), S)
        t.add, t.rem, t.ext_eq = f("sadd", S, E, S), f("srem", S, E, S), f("ext_eq_s", S, S, B)
        t.union, t.inter, t.diff, t.sub = f("sunion", S, S, S), f("sinter", S, S, S), f("sdiff", S, S, S), f("ssub", S, S, B)
        a, b = z3.Consts("a b", S)
        x, y = z3.Consts("x y", E)
        MP, A, If = MultiPattern, z3.And, z3.If
        ax = lambda nm, *r: self.ax("set " + nm, *r)
        ax("len nonneg", [a], t.len(a) >= 0, t.len(a))
        ax("len 0 is empty", [a], (t.len(a) == 0) == (a == t.empty), t.len(a))
        ax("empty has", [x], z3.Not(t.has(t.empty, x)), t.has(t.empty, x))
        ax("has len", [a, x], Implies(t.has(a, x), t.len(a) > 0), MP(t.has(a, x), t.len(a)))
        ax("add same", [a, x], t.has(t.add(a, x), x), t.add(a, x))
        ax("add has", [a, x, y], t.has(t.add(a, x), y) == z3.Or(y == x, t.has(a, y)), t.has(t.add(a, x), y), MP(t.add(a, x), t.has(a, y)))
        ax("add len", [a, x], t.len(t.add(a, x)) == t.len(a) + If(t.has(a, x), 0, 1), t.add(a, x))
        ax("rem has", [a, x, y], t.has(t.rem(a, x), y) == A(y != x, t.has(a, y)), t.has(t.rem(a, x), y), MP(t.rem(a, x), t.has(a, y)))
        ax("rem len", [a, x], t.len(t.rem(a, x)) == t.len(a) - If(t.has(a, x), 1, 0), t.rem(a, x))
        for op, g, comb in (("union", t.union, z3.Or), ("inter", t.inter, A), ("diff", t.diff, lambda p, q: A(p, z3.Not(q)))):
            ax(op + " has", [a, b, x], t.has(g(a, b), x) == comb(t.has(a, x), t.has(b, x)), t.has(g(a, b), x), MP(g(a, b), t.has(a, x)), MP(g(a, b), t.has(b, x)))
        ax("union len", [a, b], t.len(t.union(a, b)) + t.len(t.inter(a, b)) == t.len(a) + t.len(b), t.len(t.union(a, b)), t.len(t.inter(a, b)))
        ax("diff len", [a, b], t.len(t.diff(a, b)) + t.len(t.inter(a, b)) == t.len(a), t.len(t.diff(a, b)))
        ax("sub elim", [a, b, x], Implies(A(t.sub(a, b), t.has(a, x)), t.has(b, x)), MP(t.sub(a, b), t.has(a, x)))
        ax("sub intro", [a, b], z3.Or(t.sub(a, b), z3.Not(z3.ForAll([x], Implies(t.has(a, x), t.has(b, x)), patterns=[t.has(a, x), t.has(b, x)]))), t.sub(a, b))
        ax("sub len", [a, b], Implies(t.sub(a, b), A(t.len(a) <= t.len(b), Implies(t.len(a) == t.len(b), a == b))), t.sub(a, b))
        ax("ext_eq is eq", [a, b], t.ext_eq(a, b) == (a == b), t.ext_eq(a, b))
        ax("ext_eq intro", [a, b], Implies(z3.ForAll([x], t.has(a, x) == t.has(b, x), patterns=[t.has(a, x), t.has(b, x)]), t.ext_eq(a, b)), t.ext_eq(a, b))

    def set_of_list(self, ety):
        """set(xs)"""
        lt, st = self.th(ListT(ety)), self.th(SetT(ety))
        if not hasattr(st, "of_list"):
            f = st.of_list = self.fn("of_list", lt.ty, lt.sort, st.sort)
            s, x = z3.Const("s", lt.sort), z3.Const("x", self.sort(ety))
            self.ax("of_list has", [s, x], st.has(f(s), x) == lt.has(s, x), st.has(f(s), x), MultiPattern(f(s), lt.has(s, x)))
            self.ax("of_list len", [s], st.len(f(s)) <= lt.len(s), f(s))
        return st.of_list

    # -- the elements of sets and dicts, in some order
    def set_list(self, ety, xs, order):
        """The elements of the set xs as a list. `order` is a number standing for one of the
        possible orders: Python promises none for sets, and equal dicts can have different ones."""
        lt, st = self.th(ListT(ety)), self.th(SetT(ety))
        if not hasattr(st, "to_list"):
            I = z3.IntSort()
            f = st.to_list = self.fn("slist", st.ty, st.sort, I, lt.sort)
            pos = st.list_pos = self.fn("spos", st.ty, st.sort, I, self.sort(ety), I)
            a, x, o, i = z3.Const("a", st.sort), z3.Const("x", self.sort(ety)), z3.Int("o"), z3.Int("i")
            r, MP = f(a, o), MultiPattern
            ax = lambda n, *q: self.ax("slist " + n, *q)
            ax("len", [a, o], lt.len(r) == st.len(a), r)
            ax("idx", [a, o, i], Implies(z3.And(0 <= i, i < st.len(a)), z3.And(st.has(a, lt.idx(r, i)), pos(a, o, lt.idx(r, i)) == i)), lt.idx(r, i))
            ax("pos", [a, o, x], Implies(st.has(a, x), z3.And(0 <= pos(a, o, x), pos(a, o, x) < st.len(a), lt.idx(r, pos(a, o, x)) == x)), MP(r, st.has(a, x)))
            ax("has", [a, o, x], lt.has(r, x) == st.has(a, x), lt.has(r, x), MP(r, st.has(a, x)))
            ax("count", [a, o, x], lt.count(r, x) == z3.If(st.has(a, x), 1, 0), lt.count(r, x))
        return st.to_list(xs, order)

    def dict_list(self, ty, d, keys, order, what):
        """list(d.items()) or list(d.values()), in the same order as set_list(keys, order)."""
        m, ks = self.th(ty), self.set_list(ty.key, keys, order)
        ety = TupleT((ty.key, ty.val)) if what == "items" else ty.val
        lt, kt = self.th(ListT(ety)), self.th(ListT(ty.key))
        if not hasattr(m, what):
            I = z3.IntSort()
            f = self.fn("d" + what, ty, m.sort, I, lt.sort)
            setattr(m, what, f)
            c, k, o, i = z3.Const("m", m.sort), z3.Const("k", self.sort(ty.key)), z3.Int("o"), z3.Int("i")
            pos, dk = self.th(SetT(ty.key)).list_pos, lambda e: z3.substitute(keys, (d, e))
            kl = self.set_list(ty.key, dk(c), o)
            entry = lambda q: self.make(ety, [q, m.get(c, q)]) if what == "items" else m.get(c, q)
            r, ax = f(c, o), lambda n, *q: self.ax(f"d{what} {n}", *q)
            ax("len", [c, o], lt.len(r) == m.len(c), r)
            ax("idx", [c, o, i], Implies(z3.And(0 <= i, i < m.len(c)), z3.And(m.has(c, kt.idx(kl, i)), lt.idx(r, i) == entry(kt.idx(kl, i)))), lt.idx(r, i))
            at = pos(dk(c), o, k)
            ax("pos", [c, o, k], Implies(m.has(c, k), z3.And(0 <= at, at < m.len(c), kt.idx(kl, at) == k, lt.idx(r, at) == entry(k))), MultiPattern(r, m.has(c, k)))
        return getattr(m, what)(d, order)

    # -- strings are sequences of character codes
    def char(self, code):
        t = self.th(STR)
        return t.push(t.empty, code)

    def as_char(self, term):
        """The code of a string that is syntactically one character long, else None."""
        t = self.th(STR)
        if z3.is_app(term) and term.decl().eq(t.push) and term.arg(0).eq(t.empty):
            return term.arg(1)
        return None

    def str_lit(self, s: str):
        t = self.th(STR)
        if s == "":
            return t.empty
        if len(s) == 1:
            return self.char(z3.IntVal(ord(s)))
        if s not in self._lits:
            c = self._lits[s] = z3.Const(self.name(f"lit{len(self._lits)}"), t.sort)
            self.axioms.append((f"literal {s!r}", z3.And(t.len(c) == len(s), *[t.idx(c, i) == ord(ch) for i, ch in enumerate(s)])))
        return self._lits[s]
