"""Random programs: what the verifier proves must be what CPython does.

For each program we run CPython first. Then
  * if it raised, the verifier must report an error;
  * otherwise a *wrong* claim about the result must be rejected (soundness), and
    the right claim should be proved when there are no loops (usefulness)."""
import random
from collections import Counter, deque

import pytest
from util import check

from pyverus.runtime import verify  # noqa: F401  (the programs are executed without decorators)

N_BATCHES, PER_BATCH = 24, 12


class Gen:
    def __init__(self, seed):
        self.r = random.Random(seed)
        self.loops = False
        self.n = 0

    def lit(self):
        return str(self.r.choice([-7, -3, -2, -1, 0, 1, 2, 3, 5, 10]))

    def int_(self, d=2):
        r = self.r
        if d == 0:
            return r.choice(["a", "b", self.lit()])
        e = lambda: self.int_(d - 1)
        return r.choice([
            lambda: f"({e()} {r.choice(['+', '-', '*'])} {e()})", lambda: f"({e()} {r.choice(['//', '%'])} {e()})",
            lambda: f"(-{e()})", lambda: f"abs({e()})", lambda: f"min({e()}, {e()})", lambda: f"max({e()}, {e()})",
            lambda: f"({e()} if {self.bool_(d - 1)} else {e()})", lambda: "len(xs)", lambda: "xs[0]", lambda: "xs[-1]",
            lambda: f"xs[{r.choice(['1', '-2', 'a', 'b'])}]", lambda: f"xs.count({e()})", lambda: "sum(xs)", lambda: "len(st)", lambda: "len(d)",
            lambda: f"d[{e()}]", lambda: f"d.get({e()}, {e()})", lambda: f"({e()} >> 1)", lambda: f"({e()} << 2)", lambda: f"(~{e()})",
            lambda: f"int({self.bool_(d - 1)})", lambda: "ord(s[0])", lambda: "len(s)", lambda: f"({r.choice('ab')} ** 2)",
            lambda: "max(xs)", lambda: "min(xs)", self.pick, self.pick, lambda: f"Counter(xs)[{e()}]", lambda: "len(Counter(xs))", lambda: "deque(xs)[0]", lambda: "sum(d.values())", lambda: "xs.index(a)", self.lit, lambda: "a", lambda: "b",
        ])()  # fmt: skip

    def bool_(self, d=1):
        r, e = self.r, lambda: self.int_(max(d - 1, 0))
        return r.choice([
            lambda: f"({e()} {r.choice(['<', '<=', '==', '!=', '>', '>='])} {e()})", lambda: f"({e()} < {e()} <= {e()})",
            lambda: f"({e()} in xs)", lambda: f"({e()} not in st)", lambda: f"({e()} in d)",
            lambda: f"({self.bool_(0)} and {self.bool_(0)})" if d else "True", lambda: f"({self.bool_(0)} or {self.bool_(0)})" if d else "False",
            lambda: f"(not {self.bool_(0)})" if d else "(a == b)", lambda: "all(x > 0 for x in xs)", lambda: "any(x == a for x in xs)",
            lambda: f"({r.choice(['s', repr('ab')])} == s[:2])" if d else "(s == 'ab')", lambda: "('a' in s)", lambda: f"(s {r.choice(['<', '<=', '>', '>='])} {r.choice([chr(39) + 'ab' + chr(39), 's[1:]', chr(39) + 'a' + chr(39)])})", lambda: f"((a, {e()}) {r.choice(['<', '<=', '>', '>='])} (b, {e()}))", lambda: "s.startswith('a')",
            lambda: "bool(xs)", lambda: f"(xs and xs[0] > {e()})" if d else "(not xs)", lambda: f"(not s or {e()} == 1)", lambda: f"({e()} in d.values())", lambda: f"((a, {e()}) in d.items())", lambda: "(xs[::-1] == xs)", lambda: "(s == s[::-1])", lambda: "(b in deque(xs))",
        ])()  # fmt: skip

    def list_(self):
        r, e = self.r, lambda: self.int_(1)
        return r.choice([
            lambda: f"xs + [{e()}]", lambda: f"[{e()}, {e()}]", lambda: "xs[1:]", lambda: "xs[:-1]", lambda: "xs[-2:]", lambda: "xs[::-1]", lambda: "list(deque(xs))", lambda: "xs[1:9]", lambda: "xs[:abs(a)]", lambda: "xs[abs(b):]", lambda: f"[x for x in xs if x > {self.lit()}]", lambda: f"[x * 2 for x in xs if x != a]", lambda: "[i for i in range(4) if i % 2 == 0]", lambda: "xs[:2] + xs[2:]", lambda: "xs.copy()",
            lambda: f"[x + {self.lit()} for x in xs]", lambda: f"[{e()}] * 3", lambda: "sorted(xs)", self.dict_sorted, self.dict_sorted, self.sorted_, self.sorted_, lambda: f"[k[1] for k in {self.sorted_pairs()}]", lambda: "[i * i for i in range(3)]",
            lambda: "[i for i in range(1, 4)]", lambda: "list(range(5, 0, -2))",
        ])()  # fmt: skip

    def sort_args(self):
        r = self.r
        key = r.choice(["-x", "x % 2", "abs(x)", "x * a", "(x % 2, -x)", "(x == b, x)", "x > a", "a // x", "d[x]", "xs2[x]", "str2[:x % 3]", "0", self.lit()])
        key = key.replace("xs2", "[5, 1, 5]").replace("str2", "'ba'")
        return r.choice([f"key=lambda x: {key}", f"key=lambda x: {key}", f"key=lambda x: {key}, reverse=True", "key=abs", "reverse=True", f"key=lambda x: {key}, reverse={self.bool_(0)}"])

    def pick(self):
        """min and max with a key, over lists, dicts, sets and ranges"""
        r = self.r
        f, key = r.choice(["min", "max"]), r.choice(["abs", "lambda x: x % 2", "lambda x: -x", "lambda x: (x % 2, x)", "lambda x: a // x", "lambda x: 0", "None"])
        dflt = r.choice(["", "", f", default={self.lit()}"])
        return r.choice([
            f"{f}(xs, key={key}{dflt})", f"{f}(st, key={key}{dflt})", f"{f}(d, key={key}{dflt})", f"{f}(d.values(), key={key}{dflt})", f"{f}(d, key=lambda k: d[k]{dflt})",
            f"{f}(range(len(xs)), key=lambda i: xs[i]{dflt})", f"{f}(a, b, key={key})", f"{f}(d.items(), key=lambda p: p[1])[0]", f"{f}(((x % 2, x) for x in xs), key=lambda p: p[0])[1]", f"{f}(st{dflt})",
        ])

    def dict_sorted(self):
        r = self.r
        args = r.choice(["", ", key=lambda p: p[1]", ", key=lambda p: (-p[1], p[0])", ", key=lambda p: p[0] % 2, reverse=True", ", reverse=True"])
        return r.choice([f"[p[{r.choice('01')}] for p in sorted(d.items(){args})]", f"[p[{r.choice('01')}] for p in sorted(d.items(){args})]", f"sorted(d, {self.sort_args()})", f"sorted(st, {self.sort_args()})", "sorted(d.values())", "sorted(st)", "sorted(range(len(xs)), key=lambda i: xs[i])"])

    def sorted_(self):
        return f"sorted(xs, {self.sort_args()})"

    def sorted_pairs(self):
        """Pairs with many equal keys, so that the order of ties matters."""
        pairs = "[(k % 2, k) for k in xs]"
        return self.r.choice([f"sorted({pairs}, key=lambda p: p[0])", f"sorted({pairs}, key=lambda p: p[0], reverse=True)", f"sorted({pairs})", f"sorted({pairs}, key=lambda p: (s[:p[0]], b))"])

    def stmt(self, depth):
        r, e = self.r, lambda: self.int_(r.choice([0, 1, 1, 2]))
        self.n += 1
        k = f"k{self.n}"
        opts = [
            lambda: [f"{r.choice('ab')} = {e()}"], lambda: [f"{r.choice('ab')} = {e()}"], lambda: [f"{r.choice('ab')} {r.choice(['+=', '-=', '*='])} {e()}"],
            lambda: ["a, b = b, a"], lambda: [f"a, b = {e()}, {e()}"], lambda: [f"xs = {self.list_()}"], lambda: [f"xs.append({e()})"],
            lambda: [f"a = xs.pop({r.choice(['', '0', '-1', '1'])})"], lambda: [f"xs[{r.choice(['0', '-1', 'a', '1'])}] = {e()}"], lambda: [f"xs.insert({r.choice(['0', '1'])}, {e()})"],
            lambda: ["xs[0], xs[1] = xs[1], xs[0]"], lambda: ["xs[0] += 1"], lambda: ["xs.reverse()"], lambda: ["xs.sort()"], lambda: [f"xs.sort({self.sort_args()})"], lambda: [f"xs.sort({self.sort_args()})"], lambda: ["del xs[0]"], lambda: [f"xs.remove({e()})"],
            lambda: [f"xs += [{e()}]"], lambda: [f"ys{k} = xs", f"ys{k}.append({self.lit()})", f"xs = ys{k}"],
            lambda: [f"st.add({e()})"], lambda: [f"st.discard({e()})"], lambda: ["st = set(xs)"], lambda: [f"st = st {r.choice('|&-')} {{1, 2}}"], lambda: [f"st.remove({e()})"],
            lambda: [f"d[{e()}] = {e()}"], lambda: [f"del d[{e()}]"], lambda: [f"a = d.pop({e()})"], lambda: ["s = s + 'b'"], lambda: ["s = s[1:]"], lambda: ["s = 'x' + s"], lambda: ["s = s[::-1]"],
            lambda: [f"a = d.setdefault({e()}, {e()})"], lambda: [f"d.update({{{e()}: {e()}}})"], lambda: [f"st.update([{e()}, {e()}])"], lambda: [f"c{k} = Counter(xs)", f"c{k}[{e()}] += 1", f"d = dict(c{k})"],
            lambda: [f"q{k} = deque(xs)", f"q{k}.appendleft({e()})", f"a = q{k}.pop()", f"xs = list(q{k})"], lambda: [f"q{k} = deque(xs)", f"b = q{k}.popleft()", f"q{k}.append({e()})", f"xs = list(q{k})"],
        ]  # fmt: skip
        if depth:
            opts += [lambda: [f"if {self.bool_()}:", *self.block(depth - 1), "else:", *self.block(depth - 1)]] * 4
            opts += [lambda: self.try_(depth - 1)] * 5
            if self.loops:
                opts += [
                    lambda: [f"for {k} in range({r.choice(['2', 'len(xs)', '3, 0, -1'])}):", *self.block(depth - 1, k)],
                    lambda: [f"for {k} in xs.copy():", *self.block(depth - 1, k)],
                    lambda: [f"for {k} in {{1, 2}}:", *self.block(depth - 1, k)],
                    lambda: [f"{k} = 2", f"while {k} > 0:", f"    decreases({k})", f"    {k} -= 1", *self.block(depth - 1, k)],
                ] * 3
        return r.choice(opts)()

    def try_(self, depth):
        r = self.r
        body = self.block(depth)
        if r.random() < 0.3:
            body += [f"    if {self.bool_()}:", f"        raise {r.choice(['ValueError', 'KeyError', 'IndexError'])}('x')"]
        out = ["try:", *body, *self.block(depth)]
        names = r.sample(["IndexError", "KeyError", "ValueError", "ZeroDivisionError", "LookupError", "ArithmeticError", "(KeyError, ValueError)", "Exception"], r.randint(1, 3))
        fin = r.random() < 0.3
        if fin and r.random() < 0.3:
            names = []
        for n in names:
            out += [f"except {n}:", *self.block(depth)]
            if r.random() < 0.15:
                out.append("    raise")
        if names and r.random() < 0.3:
            out += ["else:", *self.block(depth)]
        return out + (["finally:", *self.block(0)] if fin else [])

    def block(self, depth, k=None):
        lines = [x for _ in range(self.r.randint(1, 3)) for x in self.stmt(depth)]
        if k:
            lines.append(f"a = {k}")
            if self.r.random() < 0.4:
                lines = [f"if {self.bool_()}:", f"    {self.r.choice(['break', 'continue'])}", *lines]
        return ["    " + x for x in lines]


INPUTS = dict(a=[-2, 0, 1, 3], b=[-3, 0, 2, 4], xs=[[], [1], [3, 1], [2, 0, 2], [1, 2, 3, 1]], d=[{}, {1: 2}, {0: 5, 3: -1}], st=[set(), {1}, {0, 2, 3}], s=["", "a", "ab", "xab"])
TYPES = dict(a="int", b="int", xs="list[int]", d="dict[int, int]", st="set[int]", s="str")
RET = "return (a, b, xs, d, st, s)"
SHOWN = ("a", "b", "xs", "d", "st", "s")


def lit(v):
    return "set()" if v == set() and isinstance(v, set) else repr(v)


def wrong(r, v):
    if isinstance(v, int):
        return v + r.choice([-1, 1])
    if isinstance(v, list):
        return r.choice([v + [0], v[:-1] if v else [1], [v[0] + 1] + v[1:] if v else [0]])
    if isinstance(v, dict):
        return {**v, 77: 0} if r.random() < 0.5 or not v else {k: x + 1 for k, x in v.items()}
    if isinstance(v, set):
        return v ^ {1}
    return v + "a" if r.random() < 0.5 or not v else v[1:]


def one(seed, tmp_path):
    g = Gen(seed)
    r = g.r
    g.loops = r.random() < 0.4
    body = [x for _ in range(r.randint(1, 4)) for x in g.stmt(2)]
    inp = {k: r.choice(v) for k, v in INPUTS.items()}
    src = "\n".join("    " + x for x in [*body, RET])
    plain = "\n".join(x for x in src.splitlines() if "decreases(" not in x)
    ns: dict = {"Counter": Counter, "deque": deque}
    exec(f"def f({', '.join(TYPES)}):\n{plain}", ns)
    import copy

    try:
        res = dict(zip(SHOWN, ns["f"](**copy.deepcopy(inp))))
        if any(isinstance(v, int) and abs(v) > 10**12 for v in res.values()):
            return "skip"
    except (IndexError, KeyError, ZeroDivisionError, ValueError):
        res = None
    # The function owns its inputs: it starts from copies of parameters pinned by `requires`.
    params = ", ".join(f"{k}0: {t}" for k, t in TYPES.items())
    pins = "\n".join(f"    requires({k}0 == {lit(v)})" for k, v in inp.items())
    start = "\n".join(f"    {k}: {t} = {k}0{'.copy()' if k in ('xs', 'd', 'st') else ''}" for k, t in TYPES.items())
    ret = "tuple[" + ", ".join(TYPES.values()) + "]"

    def claim(vals):
        es = "\n".join(f"    ensures(lambda r: r[{SHOWN.index(k)}] == {lit(v)})" for k, v in vals.items())
        return f"from collections import Counter, deque\n@verify\ndef f({params}) -> {ret}:\n{pins}\n{es}\n{start}\n{src}\n"

    if res is None:
        code = claim({})
        ok, msgs = check(tmp_path, code, timeout=2)
        assert not ok, f"seed {seed}: CPython raises, but this was verified:\n{code}"
        return "raises"
    k = r.choice(SHOWN)
    code = claim({k: wrong(r, res[k])})
    ok, msgs = check(tmp_path, code, timeout=2)
    assert not ok, f"seed {seed}: UNSOUND, proved a wrong result (real: {res}):\n{code}"
    if g.loops:
        return "loop"
    ok, msgs = check(tmp_path, claim(res), timeout=2)
    return "proved" if ok else "unproved: " + msgs[0] + "\n" + src


@pytest.mark.parametrize("batch", range(N_BATCHES))
def test_agrees_with_cpython(batch, tmp_path):
    out = [one(batch * 1000 + i, tmp_path) for i in range(PER_BATCH)]
    good, bad = out.count("proved"), [x for x in out if x.startswith("unproved")]
    # Rejecting more than Python does is allowed (e.g. xs[i] with a computed negative i), but should be the exception.
    assert len(bad) <= max(3, good), "\n\n".join(bad)


if __name__ == "__main__":
    import collections
    import pathlib
    import sys
    import tempfile

    lo, hi = map(int, sys.argv[1:3])
    with tempfile.TemporaryDirectory() as d:
        c = collections.Counter()
        for i in range(lo, hi):
            o = one(i, pathlib.Path(d))
            c[o.split("\n")[0]] += 1
            if o.startswith("unproved") and "-v" in sys.argv:
                print(i, o, "\n")
        print(c)
