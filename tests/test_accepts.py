"""Correct programs that must be proved: one per feature."""
import itertools

import pytest
import z3
from util import ROOT, check

from pyverus.cli import check_file
from pyverus.frontend import Module
from pyverus.vcgen import Verifier

CASES = {
    "for_else": "@verify\ndef f(xs: list[int]) -> bool:\n    ensures(lambda r: r == (0 in xs))\n    for i in range(len(xs)):\n        invariant(all(xs[j] != 0 for j in range(i)))\n        if xs[i] == 0:\n            found = True\n            break\n    else:\n        found = False\n    return found",
    "zip_enumerate": "@verify\ndef f(xs: list[int], ys: list[int]) -> int:\n    requires(len(xs) == len(ys))\n    n = 0\n    for i, (x, y) in enumerate(zip(xs, ys)):\n        invariant(lambda k: n == k)\n        assert x == xs[i] and y == ys[i]\n        n += 1\n    assert n == len(xs)\n    return n",
    "reversed": "@verify\ndef f(xs: list[int]) -> int:\n    requires(len(xs) > 0)\n    ensures(lambda r: r == xs[0])\n    last = xs[-1]\n    for x in reversed(xs):\n        invariant(lambda k: k == 0 or last == xs[len(xs) - k])\n        last = x\n    return last",
    "range_step": "@verify\ndef f() -> int:\n    ensures(lambda r: r == 5)\n    n = 0\n    for i in range(9, -1, -2):\n        invariant(lambda k: n == k)\n        assert i % 2 == 1\n        n += 1\n    return n",
    "while_true_break": "@verify\ndef f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r == n)\n    i = 0\n    while True:\n        invariant(0 <= i <= n)\n        decreases(n - i)\n        if i == n:\n            break\n        i += 1\n    return i",
    "partial": "@verify(partial=True)\ndef f(n: int) -> int:\n    ensures(lambda r: r == 1)\n    while n != 1:\n        n = n // 2 if n % 2 == 0 else 3 * n + 1\n    return n",
    "grid": "@verify\ndef f(n: int, m: int) -> list[list[int]]:\n    requires(n >= 0 and m > 0)\n    ensures(lambda g: len(g) == n and all(len(g[i]) == m for i in range(n)))\n    g = [[0] * m for _ in range(n)]\n    for i in range(n):\n        invariant(len(g) == n and all(len(g[k]) == m for k in range(n)))\n        g[i][0] = i\n    return g",
    "borrow_row": "@verify\ndef f(g: list[list[int]]) -> int:\n    n = 0\n    for row in g:\n        invariant(n >= 0)\n        n += len(row)\n    return n",
    "move_back": "@verify\ndef f() -> None:\n    a = [1]\n    b = a\n    b.append(2)\n    a = b\n    assert a == [1, 2]",
    "swap_lists": "@verify\ndef f() -> None:\n    a = [1]\n    b = [2]\n    a, b = b, a\n    a.append(3)\n    assert a == [2, 3] and b == [1]",
    "deepcopy": "@verify\ndef f(g: list[list[int]]) -> list[list[int]]:\n    ensures(lambda r: r == g)\n    return deepcopy(g)",
    "union_shared_field": "@dataclass(frozen=True)\nclass A:\n    n: int\n@dataclass(frozen=True)\nclass B:\n    n: int\n@verify\ndef f(x: A | B) -> int:\n    ensures(lambda r: r == x.n)\n    if isinstance(x, A):\n        return x.n\n    return x.n",
    "optional_narrowing": "@verify\ndef f(x: int | None) -> int:\n    ensures(lambda r: r >= 0)\n    if x is not None and x > 0:\n        return x\n    return 0",
    "linked_list": "@dataclass(frozen=True)\nclass Cons:\n    head: int\n    tail: Cons | None\n@spec\ndef to_list(c: Cons | None) -> list[int]:\n    decreases(c)\n    return [] if c is None else [c.head] + to_list(c.tail)\n@verify\ndef length(c: Cons | None) -> int:\n    ensures(lambda r: r == len(to_list(c)))\n    decreases(c)\n    if c is None:\n        return 0\n    return 1 + length(c.tail)",
    "rose_tree": "@dataclass(frozen=True)\nclass T:\n    v: int\n    kids: list[T]\n@verify\ndef depth(t: T) -> int:\n    ensures(lambda r: r >= 1)\n    decreases(t)\n    best = 0\n    for i in range(len(t.kids)):\n        invariant(best >= 0)\n        best = max(best, depth(t.kids[i]))\n    return best + 1",
    "mutual_recursion": "@verify\ndef even(n: int) -> bool:\n    requires(n >= 0)\n    ensures(lambda r: r == (n % 2 == 0))\n    decreases(n)\n    return True if n == 0 else odd(n - 1)\n@verify\ndef odd(n: int) -> bool:\n    requires(n >= 0)\n    ensures(lambda r: r == (n % 2 == 1))\n    decreases(n)\n    return False if n == 0 else even(n - 1)",
    "ackermann_lexicographic": "@verify\ndef ack(m: int, n: int) -> int:\n    requires(m >= 0 and n >= 0)\n    ensures(lambda r: r >= 0)\n    decreases(m, n)\n    if m == 0:\n        return n + 1\n    if n == 0:\n        return ack(m - 1, 1)\n    return ack(m - 1, ack(m, n - 1))",
    "sum_loop_lemma": "from pyverus.lib import sum_concat\n@verify\ndef f(xs: list[int], ys: list[int]) -> int:\n    ensures(lambda r: r == sum(xs + ys))\n    sum_concat(xs, ys)\n    return sum(xs) + sum(ys)",
    "sum_concrete": "@verify\ndef f() -> None:\n    assert sum([1, 2, 3, 4]) == 10",
    "fuel": "@spec\ndef fact(n: int) -> int:\n    decreases(n)\n    return 1 if n <= 0 else n * fact(n - 1)\n@verify\ndef f() -> None:\n    reveal_with_fuel(fact, 6)\n    assert fact(5) == 120",
    "strings": "@verify\ndef f(name: str) -> str:\n    ensures(lambda r: r.startswith('hi ') and len(r) == len(name) + 3)\n    return 'hi ' + name",
    "ord_chr": "@verify\ndef shift(s: str) -> str:\n    requires(all('a' <= 'a' == True for c in s) if False else True)\n    requires(len(s) > 0 and ord(s[0]) < 100)\n    ensures(lambda r: len(r) == len(s) and ord(r[0]) == ord(s[0]) + 1)\n    return chr(ord(s[0]) + 1) + s[1:]" .replace("    requires(all('a' <= 'a' == True for c in s) if False else True)\n", ""),
    "dict_update": "@verify\ndef bump(d: dict[str, int], k: str) -> None:\n    modifies(d)\n    ensures(k in d and d[k] == old(d.get(k, 0)) + 1)\n    ensures(forall(lambda j: implies(j != k, (j in d) == (j in old(d))), j=str))\n    d[k] = d.get(k, 0) + 1",
    "set_algebra": "@verify\ndef f(a: set[int], b: set[int]) -> set[int]:\n    ensures(lambda r: r <= a and r <= b and len(r) <= len(a))\n    return a & b",
    "generic_spec": "@spec\ndef first[T](xs: list[T]) -> T:\n    return xs[0]\n@verify\ndef f(xs: list[int], ys: list[str]) -> int:\n    requires(len(xs) > 0 and len(ys) > 0)\n    ensures(lambda r: r == first(xs))\n    assert first(ys) == ys[0]\n    return xs[0]",
    "module_const": "LIMIT = 10\n@verify\ndef clamp(x: int) -> int:\n    ensures(lambda r: 0 <= r <= LIMIT)\n    return max(0, min(x, LIMIT))",
    "defaults_kwargs": "@verify\ndef f(x: int, by: int = 1) -> int:\n    ensures(lambda r: r == x + by)\n    return x + by\n@verify\ndef g() -> None:\n    y = f(1)\n    z = f(by=5, x=1)\n    assert y == 2 and z == 6",
    "class_invariant": "@dataclass\nclass Counter:\n    counts: dict[str, int]\n    total: int\n    @spec\n    def ok(self) -> bool:\n        return self.total >= 0 and forall(lambda k: implies(k in self.counts, self.counts[k] >= 0), k=str)\n    @verify\n    def add(self, k: str) -> None:\n        requires(self.ok())\n        modifies(self)\n        ensures(self.ok() and self.total == old(self.total) + 1)\n        self.counts[k] = self.counts.get(k, 0) + 1\n        self.total += 1",
    "slice_clamped": "@verify\ndef f(xs: list[int]) -> None:\n    a = xs[:3]\n    assert len(a) <= 3 and all(a[i] == xs[i] for i in range(len(a)))\n    b = [1, 2]\n    assert b[:9] == b and b[5:] == [] and b[-5:] == b and b[1:0] == []",
    "chunks": "@verify\ndef f(xs: list[int], n: int) -> list[list[int]]:\n    requires(n > 0)\n    ensures(lambda r: all(len(c) <= n for c in r))\n    out: list[list[int]] = []\n    for i in range(0, len(xs), n if False else 2):\n        invariant(all(len(c) <= n for c in out))\n        out.append(xs[i:i + n])\n    return out".replace("n if False else 2", "2"),
    "filter": "@verify\ndef f(xs: list[int]) -> list[int]:\n    ensures(lambda r: all(x > 0 for x in r))\n    ensures(lambda r: all(x in r for x in xs if x > 0))\n    ensures(lambda r: all(x in xs for x in r))\n    return [x for x in xs if x > 0]",
    "filter_transform": "@verify\ndef f(xs: list[int]) -> list[int]:\n    ensures(lambda r: len(r) <= len(xs) and all(y >= 0 for y in r))\n    return [100 // x for x in xs if x != 0 and x > 0]",
    "generic_optional": "@verify\ndef first[T](xs: list[T]) -> T | None:\n    ensures(lambda r: iff(r is None, len(xs) == 0))\n    ensures(lambda r: implies(r is not None, r == xs[0]))\n    if len(xs) == 0:\n        return None\n    return xs[0]\n@verify\ndef get[T](x: T | None, default: T) -> T:\n    ensures(lambda r: r == (default if x is None else x))\n    if x is None:\n        return default\n    return x\n@verify\ndef g() -> None:\n    a = get(first([4, 5]), 0)\n    assert a == 4",
    "trusted": "@trusted\ndef read() -> int:\n    ensures(lambda r: r > 0)\n    return int(open('x').read())\n@verify\ndef f() -> int:\n    ensures(lambda r: r > 1)\n    return read() + 1",
}


@pytest.mark.parametrize("name", CASES)
def test_accepted(tmp_path, name):
    ok, msgs = check(tmp_path, CASES[name], timeout=10)
    assert ok, msgs


@pytest.mark.parametrize("path", [*sorted((ROOT / "examples").glob("*.py")), *[ROOT / "src/pyverus" / n for n in ("lib.py", "prelude.py")]], ids=lambda p: p.stem)
def test_shipped_files_verify(path):
    diags, results = check_file(path)
    assert results and not diags and all(r.ok for r in results), [(r.name, r.diagnostics) for r in results if not r.ok]


def test_division_matches_python():
    for a, b in itertools.product(range(-9, 10), range(-4, 5)):
        if b:
            for mod in (False, True):
                got = z3.simplify(Verifier.divmod(z3.IntVal(a), z3.IntVal(b), mod)).as_long()
                x, y = z3.Ints("x y")
                sym = z3.simplify(z3.substitute(Verifier.divmod(x, y, mod), (x, z3.IntVal(a)), (y, z3.IntVal(b)))).as_long()
                assert got == sym == (a % b if mod else a // b), (a, b, mod)


def test_own_definition_is_withheld_while_proving_termination():
    m = Module(ROOT / "examples/01_basics.py")
    v = Verifier(next(f for f in m.functions if f.name == "fib"))
    v.run()
    assert not [n for n, _ in v.w.axioms if "fib" in n]
