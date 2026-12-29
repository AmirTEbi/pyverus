"""Every axiom of the logical theory is a trusted statement about Python values.
Here each one is evaluated on random *real* values, so a wrong axiom shows up as False."""
import random
from collections import Counter

import pytest
import z3

from pyverus.smt import World
from pyverus.typesys import *

INTS = range(-3, 7)


class Model:
    """Interprets the theory's functions with actual Python lists, dicts and sets."""

    def __init__(self, rng):
        self.rng, self.junk = rng, {}

    def value(self, sort_name):
        r = self.rng
        name = sort_name.split("!")[0]
        elem = lambda: r.randint(0, 2)
        if name == "Int":
            return r.choice(INTS)
        if name == "str":
            return tuple(r.choice([97, 98, 97, 98, 32, 49]) for _ in range(r.randint(0, 5)))
        if name == "list[int]":
            return tuple(elem() for _ in range(r.randint(0, 5)))
        if name == "list[list[int]]":
            return tuple(tuple(elem() for _ in range(r.randint(0, 2))) for _ in range(r.randint(0, 4)))
        if name == "tuple[int, int]":
            return elem(), elem()
        if name == "list[tuple[int, int]]":
            return tuple((elem(), elem()) for _ in range(r.randint(0, 4)))
        if name == "list[str]":
            return tuple(self.value("str")[:2] for _ in range(r.randint(0, 4)))
        if name == "Bool":
            return r.random() < 0.5
        if name == "dict[int, int]":
            return frozenset({elem(): elem() for _ in range(r.randint(0, 4))}.items())
        if name == "set[int]":
            return frozenset(elem() for _ in range(r.randint(0, 4)))
        raise KeyError(name)

    def all_values(self, sort_name):
        """For quantifiers nested inside an axiom: enough values to decide them."""
        name = sort_name.split("!")[0]
        assert name == "Int", name
        return INTS

    def unspecified(self, key, sort_name):
        """Outside its domain a function may return anything, but always the same thing."""
        if key not in self.junk:
            self.junk[key] = self.value(sort_name)
        return self.junk[key]

    def apply(self, name, a, ret):
        op = name.split("<")[0]
        if op.startswith("sort"):
            n, i = int(op.lstrip("sortbyrcd")), a[-1]
            key, rev = SORTS[n]
            caps = a[1:] if op.startswith("sortby") else a[1:-1]
            if rev is None:
                *caps, rev = caps
            order = sorted(range(len(a[0])), key=lambda i: key(a[0][i], *caps), reverse=rev)
            if op.startswith("sortby"):
                return tuple(a[0][i] for i in order)
            if not 0 <= i < len(order):
                return i
            return order[i] if op.startswith("sortsrc") else order.index(i)
        junk = lambda: self.unspecified((name, *a), ret)
        if op.startswith("str_"):
            return string_method(op[4:].split("!")[0].rstrip("0123456789"), a, junk)
        at = lambda s, i: s[i] if 0 <= i < len(s) else junk()
        d = lambda m: dict(m)
        return {
            "len": lambda: len(a[0]), "idx": lambda: at(*a), "empty": lambda: (),
            "push": lambda: a[0] + (a[1],),
            "upd": lambda: a[0][: a[1]] + (a[2],) + a[0][a[1] + 1:] if 0 <= a[1] < len(a[0]) else self.same_len(name, a),
            "cat": lambda: a[0] + a[1],
            "slice": lambda: a[0][max(a[1], 0): max(a[2], 0)],
            "ext_eq": lambda: a[0] == a[1], "ext_eq_d": lambda: a[0] == a[1], "ext_eq_s": lambda: a[0] == a[1],
            "has": lambda: a[1] in a[0], "pos": lambda: a[0].index(a[1]) if a[1] in a[0] else junk(),
            "count": lambda: a[0].count(a[1]), "repeat": lambda: (a[0],) * a[1],
            "max": lambda: max(a[0]) if a[0] else junk(), "min": lambda: min(a[0]) if a[0] else junk(),
            "slist": lambda: shuffled(*a), "spos": lambda: shuffled(a[0], a[1]).index(a[2]) if a[2] in a[0] else junk(),
            "ditems": lambda: tuple((k, d(a[0])[k]) for k in shuffled(frozenset(d(a[0])), a[1])), "dvalues": lambda: tuple(d(a[0])[k] for k in shuffled(frozenset(d(a[0])), a[1])),
            "strlt": lambda: a[0] < a[1], "strdiff": lambda: next((i for i, (x, y) in enumerate(zip(*a)) if x != y), min(map(len, a))),
            "of_list": lambda: frozenset(a[0]),
            "dlen": lambda: len(a[0]), "dhas": lambda: a[1] in d(a[0]), "dget": lambda: d(a[0])[a[1]] if a[1] in d(a[0]) else junk(),
            "dempty": lambda: frozenset(), "dupd": lambda: frozenset({**d(a[0]), a[1]: a[2]}.items()),
            "drem": lambda: frozenset((k, v) for k, v in a[0] if k != a[1]), "dkeys": lambda: frozenset(d(a[0])),
            "rev": lambda: a[0][::-1], "counter": lambda: frozenset(Counter(a[0]).items()), "dmerge": lambda: frozenset({**d(a[0]), **d(a[1])}.items()),
            "slen": lambda: len(a[0]), "shas": lambda: a[1] in a[0], "sempty": lambda: frozenset(),
            "sadd": lambda: a[0] | {a[1]}, "srem": lambda: a[0] - {a[1]}, "sunion": lambda: a[0] | a[1],
            "sinter": lambda: a[0] & a[1], "sdiff": lambda: a[0] - a[1], "ssub": lambda: a[0] <= a[1],
        }[op]()  # fmt: skip

    def same_len(self, name, a):
        return a[0]


def string_method(name, a, junk):
    """The real method. Strings are tuples of character codes here."""
    text = lambda v: "".join(map(chr, v)) if isinstance(v, tuple) else v
    code = lambda v: tuple(map(ord, v)) if isinstance(v, str) else tuple(map(code, v)) if isinstance(v, list) else v
    args = [[text(x) for x in v] if name == "join" and i else text(v) for i, v in enumerate(a)]
    try:
        if name in ("int", "isint"):
            r = int(args[0])
            return True if name == "isint" else r
        return code(getattr(args[0], name)(*args[1:]))
    except ValueError:
        return False if name == "isint" else junk()


def shuffled(s, order):
    """The set s in one of its possible orders."""
    xs = sorted(s)
    random.Random(order).shuffle(xs)
    return tuple(xs)


def compile_(e):
    """Z3 term -> function(model, env), so that Z3 is not consulted for every sample."""
    if z3.is_quantifier(e):
        assert e.is_forall() and e.num_vars() == 1
        body, sort = compile_(e.body()), e.var_sort(0).name()
        return lambda m, env: all(body(m, [v, *env]) for v in m.all_values(sort))
    if z3.is_var(e):
        i = z3.get_var_index(e)
        return lambda m, env: env[i]
    k = e.decl().kind()
    a = [compile_(c) for c in e.children()]
    if k == z3.Z3_OP_IMPLIES:
        return lambda m, env: not a[0](m, env) or a[1](m, env)
    if k == z3.Z3_OP_ITE:
        return lambda m, env: a[1](m, env) if a[0](m, env) else a[2](m, env)
    if k == z3.Z3_OP_ANUM:
        n = e.as_long()
        return lambda m, env: n
    ops = {
        z3.Z3_OP_AND: lambda *x: all(x), z3.Z3_OP_OR: lambda *x: any(x), z3.Z3_OP_NOT: lambda x: not x,
        z3.Z3_OP_EQ: lambda x, y: x == y, z3.Z3_OP_DISTINCT: lambda x, y: x != y, z3.Z3_OP_LE: lambda x, y: x <= y, z3.Z3_OP_LT: lambda x, y: x < y,
        z3.Z3_OP_GE: lambda x, y: x >= y, z3.Z3_OP_GT: lambda x, y: x > y, z3.Z3_OP_ADD: lambda *x: sum(x),
        z3.Z3_OP_SUB: lambda x, *y: x - sum(y), z3.Z3_OP_UMINUS: lambda x: -x, z3.Z3_OP_IDIV: lambda x, y: x // y, z3.Z3_OP_MUL: lambda x, y: x * y, z3.Z3_OP_MOD: lambda x, y: x % y, z3.Z3_OP_TRUE: lambda: True, z3.Z3_OP_FALSE: lambda: False,
    }  # fmt: skip
    if k in ops:
        return lambda m, env: ops[k](*[f(m, env) for f in a])
    if k == z3.Z3_OP_DT_CONSTRUCTOR:
        return lambda m, env: tuple(f(m, env) for f in a)
    if k == z3.Z3_OP_DT_ACCESSOR:
        n = next(j for j in range(2) if e.arg(0).sort().accessor(0, j).eq(e.decl()))
        return lambda m, env: a[0](m, env)[n]
    assert k == z3.Z3_OP_UNINTERPRETED, e
    name, ret = e.decl().name(), e.decl().range().name()
    return lambda m, env: m.apply(name, [f(m, env) for f in a], ret)


# (key, reverse) as Python code; the same keys as Z3 terms are in theory(). Many ties, to test stability.
SORTS = [
    (lambda x: x % 2, False), (lambda x: x % 2, True), (lambda x, c: x == c, False), (lambda x: (x == 1, -x), True),
    (lambda x: len(x), True), (lambda x: x, False), (lambda x, c: x // 2 * c, None), (lambda x: x, False),
]


def sorts(w):
    x, c = z3.Ints("x c")
    pair = TupleT((BOOL, INT))
    for i, (kty, key) in enumerate([(INT, x % 2), (INT, x % 2), (BOOL, x == c), (pair, w.make(pair, [x == 1, -x]))]):
        w.sorted_by(INT, z3.Const("xs", w.sort(ListT(INT))), x, kty, key, z3.BoolVal(SORTS[i][1]))
    s = z3.Const("s", w.sort(STR))
    for kty, key, i in ((INT, w.th(STR).len(s), 4), (STR, s, 5)):
        w.sorted_by(STR, z3.Const("ss", w.sort(ListT(STR))), s, kty, key, z3.BoolVal(SORTS[i][1]))
    w.sorted_by(INT, z3.Const("xs", w.sort(ListT(INT))), x, INT, x / 2 * c, z3.Bool("r"))
    w.sorted_by(INT, z3.Const("xs", w.sort(ListT(INT))), x, INT, x, z3.BoolVal(False))


def theory():
    w = World({})
    for t in (ListT(INT), ListT(ListT(INT)), STR, DictT(INT, INT), SetT(INT)):
        w.th(t)
    w.minmax("min"), w.minmax("max"), w.set_of_list(INT), sorts(w)
    from pyverus.vcgen import V

    from types import SimpleNamespace

    from pyverus.vcgen import Verifier

    ty = DictT(INT, INT)
    d = z3.Const("d", w.sort(ty))
    keys = Verifier.keys_of(SimpleNamespace(w=w), V(d, ty))
    for what in ("items", "values"):
        w.dict_list(ty, d, keys, z3.IntVal(0), what)
    w.reverse(ListT(INT)), w.reverse(STR), w.counter_of(INT), w.merged(ty)
    a, b, l = z3.Const("a", w.sort(STR)), z3.Const("b", w.sort(STR)), z3.Const("l", w.sort(ListT(STR)))
    consts = {STR: [b, z3.Const("c", w.sort(STR))], ListT(STR): [l]}
    for name, (want, _) in Verifier.STR_METHODS.items():
        w.str_method(name, a, *[consts[t][i] for i, t in enumerate(want)])
        if name in ("strip", "lstrip", "rstrip", "split"):
            w.str_method(name, a)
    w.str_method("int", a), w.str_method("isint", a)
    return w.axioms


AXIOMS = theory()


@pytest.mark.parametrize("i", range(len(AXIOMS)), ids=[f"{i}-{n}" for i, (n, _) in enumerate(AXIOMS)])
def test_axiom_is_true_of_python(i):
    name, ax = AXIOMS[i]
    rng = random.Random(i)
    q = z3.is_quantifier(ax)
    f = compile_(ax.body() if q else ax)
    sorts = [ax.var_sort(j).name() for j in range(ax.num_vars())] if q else []
    for _ in range(1500):
        m = Model(rng)
        vs = [m.value(x) for x in sorts]
        assert f(m, vs[::-1]), f"axiom {name!r} is false for {vs}:\n{ax}"
