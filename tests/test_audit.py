"""`pyverus audit`: does it find contracts that say too little, and leave good ones alone?"""
import textwrap

import pytest
from test_cli import run
from util import HEADER, ROOT

from pyverus.audit import audit
from pyverus.frontend import Module

CASES = {
    # -- contracts that say everything: proved, without changing any code
    "exact number": ("exact", "def f(x: int) -> int:\n    ensures(lambda r: r == 2 * x)\n    return x + x"),
    "exact by several clauses": ("exact", "def f(a: int, b: int) -> int:\n    ensures(lambda r: r >= a and r >= b)\n    ensures(lambda r: r == a or r == b)\n    return a if a > b else b"),
    "exact list": ("exact", "def f(xs: list[int]) -> list[int]:\n    ensures(lambda r: len(r) == len(xs) and all(r[i] == xs[i] + 1 for i in range(len(xs))))\n    return [x + 1 for x in xs]"),
    "exact change": ("exact", "def f(xs: list[int]) -> None:\n    modifies(xs)\n    ensures(xs == old(xs) + [1])\n    xs.append(1)"),
    "exact because of requires": ("exact", "def f(x: int) -> int:\n    requires(x == 3)\n    ensures(lambda r: r == x or x != 3)\n    return x"),
    "nothing to promise": ("exact", "def f(x: int) -> None:\n    y = x"),
    # -- contracts with a gap
    "no promise": ("weak", "def f(x: int) -> int:\n    return x"),
    "no promise about a change": ("weak", "def f(xs: list[int]) -> None:\n    modifies(xs)\n    xs.append(1)"),
    "only a bound": ("weak", "def f(xs: list[int]) -> int:\n    requires(len(xs) > 0)\n    ensures(lambda r: all(x <= r for x in xs))\n    return max(xs)"),
    "only sorted": ("weak", "def f(xs: list[int]) -> list[int]:\n    ensures(lambda r: all(r[i] <= r[i + 1] for i in range(len(r) - 1)))\n    return sorted(xs)"),
    "only the length": ("weak", "def f(xs: list[int]) -> list[int]:\n    ensures(lambda r: len(r) == len(xs))\n    return [x + 1 for x in xs]"),
    "a promise that never applies": ("weak", "def f(xs: list[int]) -> int:\n    ensures(lambda r: implies(len(xs) < 0, r == 5))\n    return 0"),
    "one case forgotten": ("weak", "def f(x: int) -> int:\n    ensures(lambda r: implies(x > 0, r == 1))\n    if x > 0:\n        return 1\n    return -1"),
    "one of two changes": ("weak", "def f(xs: list[int], ys: list[int]) -> None:\n    modifies(xs, ys)\n    ensures(xs == old(xs) + [1])\n    xs.append(1)\n    ys.append(2)"),
    "raising is optional": ("weak", "def f(x: int) -> int:\n    raises(ValueError, x < 0)\n    ensures(lambda r: r == x)\n    if x < 0:\n        raise ValueError()\n    return x"),
    "hidden by the invariant": ("weak", "def f(xs: list[int]) -> int:\n    ensures(lambda r: r >= 0)\n    n = 0\n    for x in xs:\n        invariant(lambda k: n == k)\n        n += 1\n    return n"),
    "impossible requires": ("weak", "def f(x: int) -> int:\n    requires(x > 0 and x < 0)\n    ensures(lambda r: r == 1)\n    return x"),
    # -- no gap, although that cannot be proved
    "raising is required": ("no gap", "def f(x: int) -> int:\n    raises(ValueError, x < 0)\n    ensures(lambda r: r == x and x >= 0)\n    if x < 0:\n        raise ValueError()\n    return x"),
    # -- other
    "cannot be compared": ("unclear", "def f(xs: list[int]) -> int:\n    requires(forall(lambda i: implies(0 <= i < len(xs), xs[i] > 0)))\n    ensures(lambda r: r >= 0)\n    return len(xs)"),
    "not proved": ("unproved", "def f(x: int) -> int:\n    ensures(lambda r: r > x)\n    return x"),
}


def go(tmp_path, code, name="f"):
    p = tmp_path / f"case_{name.replace('.', '_')}.py"
    p.write_text(HEADER + code)
    return audit(next(f for f in Module(p).functions if f.name == name))


@pytest.mark.parametrize("name", CASES)
def test_verdict(name, tmp_path):
    want, code = CASES[name]
    r = go(tmp_path, "@verify\n" + code + "\n")
    assert r.verdict == want, r


def test_method_and_recursion(tmp_path):
    r = go(tmp_path, textwrap.dedent("""
        @dataclass
        class Counter:
            n: int

            @verify
            def add(self, k: int) -> None:
                modifies(self)
                ensures(self.n >= old(self.n))
                requires(k >= 0)
                self.n += k
        """), "Counter.add")
    assert r.verdict == "weak" and r.changes[0].what == "the function does nothing"
    assert r.changes[0].before != r.changes[0].now and "Counter(n=" in r.changes[0].now
    r = go(tmp_path, "@verify\ndef f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r >= 0)\n    decreases(n)\n    if n == 0:\n        return 0\n    return f(n - 1) + 1\n")
    assert r.verdict == "weak"


def test_changed_recursive_functions_call_themselves(tmp_path):
    import ast

    from pyverus.testing import Comparison

    p = tmp_path / "rec.py"
    p.write_text(HEADER + "@verify\ndef f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r >= 0)\n    decreases(n)\n    if n == 0:\n        return 0\n    return f(n - 1) + 1\n")
    f = Module(p).functions[0]
    changed = ast.parse(ast.unparse(f.node).replace("f(n - 1) + 1", "f(n - 1) + 2")).body[0]
    _, before, now = Comparison(f).difference(changed)
    assert (before, now) == ("returns 1", "returns 2")
    new = Comparison(f).compile(ast.parse("def f(n):\n    return 0 if n == 0 else f(n - 1) + 2").body[0])
    assert new(5) == 10


def test_what_is_reported_is_true(tmp_path):
    """The shown result must really keep the contract, and really differ."""
    r = go(tmp_path, "@verify\ndef f(a: int, b: int) -> int:\n    requires(a <= b)\n    ensures(lambda m: a <= m <= b)\n    return a + (b - a) // 2\n")
    assert r.verdict == "weak" and len(r.changes) == 2
    for c in r.changes:
        v = dict(c.values)
        a, b, now = int(v["a"]), int(v["b"]), int(c.now.split()[-1])
        assert a <= now <= b and now != a + (b - a) // 2 and c.before == f"returns {a + (b - a) // 2}"


def test_command_line(tmp_path):
    good, bad = tmp_path / "good.py", tmp_path / "bad.py"
    good.write_text(HEADER + "print('loud')\n@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r == x)\n    return x\n")
    bad.write_text(HEADER + "@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r >= x)\n    return x\n")
    assert run("-m", "pyverus.cli", "audit", good).returncode == 0
    r = run("-m", "pyverus.cli", "audit", "-j", 2, good, bad)
    assert r.returncode == 1 and "1 exact" in r.stdout and "1 weak" in r.stdout and "now:    returns 1\n" in r.stdout
    assert run("-m", "pyverus.cli", "audit", "-f", "nope", good).returncode == 2


def test_skill_is_printed():
    r = run("-m", "pyverus.cli", "skill")
    assert r.returncode == 0 and r.stdout.startswith("---\nname: pyverus\n") and "--contract" in r.stdout


def test_examples_in_the_skill_verify(tmp_path):
    import re

    blocks = re.findall(r"```python\n(.*?)```", (ROOT / "src/pyverus/SKILL.md").read_text(), re.S)
    p = tmp_path / "s.py"
    p.write_text("from pyverus import *\n" + "\n".join(blocks))
    assert blocks and run("-m", "pyverus.cli", "check", "--no-cheating", p).returncode == 0
