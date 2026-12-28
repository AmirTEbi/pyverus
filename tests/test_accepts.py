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
    "try_key": '@verify\ndef f(d: dict[str, int], k: str) -> int:\n    ensures(lambda r: r == (d[k] if k in d else 0))\n    try:\n        return d[k]\n    except KeyError:\n        return 0',
    "try_index_div": '@verify\ndef f(xs: list[int], i: int, b: int) -> int | None:\n    requires(i >= 0)\n    ensures(lambda r: iff(r is None, i >= len(xs) or b == 0))\n    try:\n        r = xs[i] // b\n    except (IndexError, ZeroDivisionError):\n        return None\n    else:\n        return r',
    "try_call": "@verify\ndef parse(x: int) -> int:\n    raises(ValueError, x < 0)\n    ensures(lambda r: r == x and x >= 0)\n    if x < 0:\n        raise ValueError('negative')\n    return x\n@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r == max(x, 0))\n    try:\n        return parse(x)\n    except ValueError as e:\n        print(f'bad input: {e}', str(e))\n        return 0",
    "try_in_loop": '@verify\ndef f(d: dict[int, int], ks: list[int]) -> int:\n    ensures(lambda r: 0 <= r <= len(ks))\n    missing = 0\n    for k in ks:\n        invariant(lambda n: 0 <= missing <= n)\n        try:\n            v = d[k]\n        except KeyError:\n            missing += 1\n            continue\n    return missing',
    "loop_in_try": '@verify\ndef f(d: dict[int, int], ks: list[int]) -> bool:\n    ensures(lambda r: r == all(k in d for k in ks))\n    try:\n        for k in ks:\n            invariant(lambda n: all(ks[j] in d for j in range(n)))\n            v = d[k]\n    except KeyError:\n        return False\n    return True',
    "finally_all_exits": '@dataclass\nclass Lock:\n    held: bool\n@verify\ndef f(l: Lock, xs: list[int], b: bool) -> int:\n    requires(not l.held)\n    modifies(l)\n    ensures(not l.held)\n    raises(IndexError, len(xs) == 0)\n    l.held = True\n    try:\n        if b:\n            return 1\n        return xs[0]\n    finally:\n        l.held = False',
    "propagate": '@verify\ndef get(d: dict[int, int], k: int) -> int:\n    raises(KeyError, k not in d)\n    ensures(lambda r: k in d and r == d[k])\n    return d[k]\n@verify\ndef twice(d: dict[int, int], k: int) -> int:\n    raises(KeyError, k not in d)\n    return 2 * get(d, k)',
    "custom_exception": 'class AppError(Exception):\n    """doc"""\nclass Missing(AppError):\n    pass\n@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r == 1)\n    try:\n        if x > 0:\n            raise Missing(\'x\')\n        raise ValueError\n    except AppError:\n        assert x > 0\n        return 1\n    except Exception:\n        assert x <= 0\n        return 1',
    "reraise": '@verify\ndef f(d: dict[int, int]) -> int:\n    raises(KeyError, 1 not in d)\n    ensures(1 in d)\n    try:\n        return d[1]\n    except LookupError:\n        raise\n@verify\ndef g(d: dict[int, int]) -> int:\n    ensures(lambda r: implies(1 not in d, r == 0))\n    try:\n        return f(d)\n    except KeyError as e:\n        return 0',
    "translate_exception": "@verify\ndef f(d: dict[int, int]) -> int:\n    raises(ValueError, 1 not in d)\n    try:\n        return d[1]\n    except KeyError as e:\n        raise ValueError(f'no {1}') from e",
    "comprehension_in_try": '@verify\ndef f(d: dict[int, int], ks: list[int]) -> list[int]:\n    ensures(lambda r: implies(all(k in d for k in ks), len(r) == len(ks)))\n    try:\n        return [d[k] for k in ks]\n    except KeyError:\n        assert not all(k in d for k in ks)\n        return []',
    "sort_key_field": '@dataclass(frozen=True)\nclass P:\n    name: str\n    age: int\n@verify\ndef f(ps: list[P]) -> list[P]:\n    ensures(lambda r: permutation(r, ps) and all(r[i].age <= r[j].age for j in range(len(r)) for i in range(j)))\n    ensures(lambda r: r == sorted(ps, key=lambda q: q.age))\n    return sorted(ps, key=lambda p: p.age)',
    "sort_key_reverse": '@dataclass(frozen=True)\nclass P:\n    name: str\n    age: int\n@verify\ndef f(ps: list[P]) -> P:\n    requires(len(ps) > 0)\n    ensures(lambda r: r in ps and all(p.age <= r.age for p in ps))\n    return sorted(ps, key=lambda p: p.age, reverse=True)[0]',
    "sort_key_tuple_str": '@dataclass(frozen=True)\nclass P:\n    name: str\n    age: int\n@verify\ndef f(ps: list[P]) -> None:\n    modifies(ps)\n    ensures(permutation(ps, old(ps)))\n    ensures(all((-ps[i].age, ps[i].name) <= (-ps[j].age, ps[j].name) for j in range(len(ps)) for i in range(j)))\n    ps.sort(key=lambda p: (-p.age, p.name))',
    "sort_stable": '@verify\ndef f(a: str, b: str, r: bool) -> None:\n    requires(len(a) == len(b))\n    assert sorted([a, b], key=len) == [a, b]\n    assert sorted([a, b], key=len, reverse=True) == [a, b]\n@verify\ndef g(a: str, b: str, r: bool) -> None:\n    requires(len(a) == len(b))\n    assert sorted([a, b], key=len, reverse=r) == [a, b]',
    "sort_concrete": "@verify\ndef f() -> None:\n    xs = sorted([(2, 'a'), (1, 'b')])\n    assert xs[0] == (1, 'b') and xs[1] == (2, 'a')\n    ys = sorted([1, 3], reverse=True)\n    assert ys[0] == 3 and ys[1] == 1\n    zs = sorted([True, False])\n    assert not zs[0] and zs[1]\n    assert sorted([3, 1, 2]) == [1, 2, 3] and sorted([3, 1, 2], key=lambda x: -x) == [3, 2, 1]\n    assert sorted([4, 5, 6], key=lambda x: 0) == [4, 5, 6]",
    "sort_captured": '@verify\ndef f(xs: list[int], c: int) -> list[int]:\n    requires(len(xs) > 0)\n    ensures(lambda r: r[0] in xs and all(abs(r[0] - c) <= abs(x - c) for x in xs))\n    return sorted(xs, key=lambda x: abs(x - c))',
    "sort_mutable_elements": '@dataclass\nclass M:\n    k: int\n    n: int\n@verify\ndef f(ms: list[M]) -> None:\n    modifies(ms)\n    ensures(len(ms) == len(old(ms)) and all(ms[i].k >= ms[j].k for j in range(len(ms)) for i in range(j)))\n    ms.sort(key=lambda m: m.k, reverse=True)',
    "sort_key_safe": '@verify\ndef f(d: dict[str, int], xs: list[str]) -> list[str]:\n    requires(all(x in d for x in xs))\n    return sorted(xs, key=lambda x: d[x])',
    "sort_key_raises": '@verify\ndef f(xs: list[int]) -> None:\n    modifies(xs)\n    ensures(len(xs) == len(old(xs)))\n    try:\n        xs.sort(key=lambda x: 10 // x)\n    except ZeroDivisionError:\n        assert xs == old(xs) and 0 in xs',
    "sort_other_field": '@dataclass\nclass S:\n    items: list[int]\n    weight: dict[int, int]\n    @verify\n    def go(self) -> None:\n        requires(all(i in self.weight for i in self.items))\n        modifies(self)\n        ensures(permutation(self.items, old(self.items)))\n        self.items.sort(key=lambda i: self.weight[i], reverse=len(self.items) > 2)',
    "sort_same_function": '@verify\ndef f(xs: list[int], c: int) -> None:\n    ys = sorted(xs, key=lambda x: x * c)\n    assert forall(lambda i: implies(i == c, sorted(xs, key=lambda y: y * i) == ys), triggers=lambda i: tuple1(i))\n@spec\ndef tuple1(i: int) -> int:\n    return i',
    "string_order": "@verify\ndef f(a: str, b: str, c: str) -> None:\n    assert '' <= a and not a < a and a <= a\n    assert (a < b) + (a == b) + (a > b) == 1\n    assert implies(a <= b and b <= c, a <= c) and implies(a < b and b < c, a < c)\n    assert 'ab' < 'b' and 'ab' < 'abc' and 'Z' < 'a' and a <= a + b",
    "tuple_order": '@verify\ndef f(a: tuple[int, str, bool], b: tuple[int, str, bool]) -> None:\n    assert implies(a[0] < b[0], a < b)\n    assert implies(a[0] == b[0] and a[1] < b[1], a < b and b > a)\n    assert (a <= b) == (not b < a) and (1, False) < (1, True)',
    "order_top": '@verify\ndef top(d: dict[str, int]) -> list[tuple[str, int]]:\n    ensures(lambda r: len(r) == len(d) and all(k in d and d[k] == v for k, v in r))\n    ensures(lambda r: all((k, d[k]) in r for k in d))\n    ensures(lambda r: all(r[i][1] >= r[j][1] for j in range(len(r)) for i in range(j)))\n    return sorted(d.items(), key=lambda kv: kv[1], reverse=True)',
    "order_rank": '@verify\ndef rank(d: dict[str, int]) -> list[tuple[str, int]]:\n    ensures(lambda r: r == sorted(d.items(), key=lambda kv: (-kv[1], kv[0])))\n    return sorted(d.items(), key=lambda kv: (-kv[1], kv[0]))',
    "order_best": '@verify\ndef best(d: dict[str, int]) -> str:\n    requires(len(d) > 0)\n    ensures(lambda r: r in d and all(d[k] <= d[r] for k in d))\n    return max(d, key=lambda k: d[k])',
    "order_argmin": '@verify\ndef argmin(xs: list[int]) -> int:\n    requires(len(xs) > 0)\n    ensures(lambda r: 0 <= r < len(xs) and all(xs[r] <= x for x in xs) and all(xs[r] < xs[i] for i in range(r)))\n    return min(range(len(xs)), key=lambda i: xs[i])',
    "order_keys": '@verify\ndef keys(d: dict[int, int], s: set[int]) -> list[int]:\n    ensures(lambda r: r == sorted(d) and all(r[i] < r[j] for j in range(len(r)) for i in range(j)))\n    m = max(s, default=0)\n    assert all(x <= m for x in s)\n    v = sorted(d.values())\n    assert len(v) == len(d) and all(d[k] in v for k in d)\n    return sorted(d.keys())',
    "order_conc": "@verify\ndef conc(a: str, b: str) -> None:\n    assert max([(1, 'a'), (1, 'b')], key=lambda t: t[0]) == (1, 'a')\n    assert min((1, 'a'), (1, 'b'), key=lambda t: t[0]) == (1, 'a')\n    assert max(a, b) >= a and max(3, -5, key=abs) == -5",
    "order_emp": '@verify\ndef emp(xs: list[str]) -> str | None:\n    ensures(lambda r: iff(r is None, len(xs) == 0))\n    return max(xs, key=len, default=None)',
    "order_gen": '@verify\ndef gen(xs: list[int]) -> int:\n    ensures(lambda r: r >= 0 and all(abs(x) <= r for x in xs))\n    return max((abs(x) for x in xs), default=0)',
    "minmax_key_objects": '@dataclass(frozen=True)\nclass P:\n    name: str\n    age: int\n@verify\ndef f(ps: list[P]) -> P:\n    requires(len(ps) > 0)\n    ensures(lambda r: r == max(ps, key=lambda p: p.age) and r in ps and all(p.age <= r.age for p in ps))\n    return max(ps, key=lambda p: p.age)',
    "minmax_try": '@verify\ndef f(d: dict[str, int]) -> int:\n    ensures(lambda r: iff(r == -1, len(d) == 0) or r < 0)\n    try:\n        return max(d.values())\n    except ValueError:\n        assert len(d) == 0\n        return -1',
    "minmax_first": '@verify\ndef f(a: str, b: str) -> None:\n    requires(len(a) == len(b))\n    assert max(a, b, key=len) == a and min([a, b], key=len) == a',
    "argsort": '@verify\ndef f(xs: list[int]) -> list[int]:\n    ensures(lambda r: len(r) == len(xs) and all(0 <= i < len(xs) for i in r))\n    ensures(lambda r: all(xs[r[i]] <= xs[r[j]] for j in range(len(r)) for i in range(j)))\n    return sorted(range(len(xs)), key=lambda i: xs[i])',
    "sorted_set_unique": '@verify\ndef f(xs: list[int]) -> list[int]:\n    ensures(lambda r: all(r[i] < r[j] for j in range(len(r)) for i in range(j)))\n    ensures(lambda r: all(x in r for x in xs) and all(x in xs for x in r) and len(r) <= len(xs))\n    return sorted(set(xs))',
    "sorted_mutable_values_keys": '@verify\ndef f(d: dict[str, list[int]]) -> list[str]:\n    ensures(lambda r: len(r) == len(d))\n    return sorted(d, key=lambda k: len(d[k]))',
    "sorted_items_loop": '@verify\ndef f(d: dict[str, int]) -> int:\n    n = 0\n    for k, v in sorted(d.items()):\n        invariant(lambda i: n == i)\n        assert k in d and d[k] == v\n        n += 1\n    assert n == len(d)\n    return n',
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
