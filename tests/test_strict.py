"""`check --no-cheating` and `check --contract`: is every way to cheat on a proof refused?"""
import json
import textwrap

import pytest
from test_cli import run
from util import HEADER

GOOD = "@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r > x)\n    return x + 1\n"
BAD_BODY = "@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r > x)\n    {}\n"

# name -> (code, part of the message)
CHEATS = {
    "assume": (BAD_BODY.format("assume(False)\n    return x"), "assume(...) is believed"),
    "assume, renamed": ("from pyverus import assume as sure\n" + BAD_BODY.format("sure(False)\n    return x"), "assume(...) is believed"),
    "assume in a branch": (BAD_BODY.format("if x > 0:\n        assume(False)\n    return x + 1"), "assume(...) is believed"),
    "assume in a lemma": (GOOD + "@proof\ndef p() -> None:\n    ensures(False)\n    assume(False)\n", "assume(...) is believed"),
    "assume in a method": (GOOD + "@dataclass\nclass A:\n    n: int\n    @verify\n    def m(self) -> int:\n        ensures(lambda r: r == 7)\n        assume(False)\n        return 0\n", "assume(...) is believed"),
    "trusted": (GOOD.replace("@verify", "@trusted"), "f is @trusted"),
    "tested": (GOOD.replace("@verify", "@tested"), "f is @tested"),
    "partial": ("@verify(partial=True)\ndef f(x: int) -> int:\n    ensures(lambda r: r > x)\n    while True:\n        pass\n", "may run forever"),
    "not decorated": (GOOD + "def g(x: int) -> int:\n    return x // 0\n", "g is not verified"),
    "method not decorated": (GOOD + "@dataclass\nclass A:\n    n: int\n    def m(self) -> int:\n        return 1 // 0\n", "A.m is not verified"),
    "impossible requires": (GOOD + "@verify\ndef g(x: int) -> int:\n    requires(x > 0 and x < 0)\n    ensures(lambda r: r == 5)\n    return x\n", "contradict each other"),
    "code at import": (GOOD + "globals()['f'] = lambda x: 0\n", "runs when the file is imported"),
    "code at import, assigned": (GOOD + "_ = globals().update(f=lambda x: 0)\n", "runs when the file is imported"),
    "code at import, attribute": (GOOD + "f.__code__ = f.__code__\n", "runs when the file is imported"),
    "code at import, not the main guard": (GOOD + "if True:\n    globals()['f'] = None\n", "runs when the file is imported"),
    "code at import, else of the main guard": (GOOD + "if __name__ == '__main__':\n    pass\nelse:\n    globals()['f'] = None\n", "runs when the file is imported"),
    "class pyverus skips": (GOOD + "class A:\n    def m(self):\n        return 1 // 0\n", "A.m is not verified"),
    "import of a local file": (GOOD + "import evil\n", "importing `evil` runs code"),
    "import of a package": (GOOD + "from numpy import array\n", "importing `numpy` runs code"),
    "local file named like a standard one": (GOOD + "import random\n", "importing `random` runs code"),
    "nothing at all": ("", "nothing was verified"),
}


@pytest.mark.parametrize("name", CHEATS)
def test_cheats_are_refused(name, tmp_path):
    code, msg = CHEATS[name]
    p = tmp_path / "c.py"
    p.write_text(HEADER + code)
    if "local file" in name:
        (tmp_path / "evil.py").write_text("")
        (tmp_path / "random.py").write_text("")
    r = run("-m", "pyverus.cli", "check", "--no-cheating", p)
    assert r.returncode == 1 and msg in r.stdout, r.stdout + r.stderr


def test_honest_code_is_accepted(tmp_path):
    p = tmp_path / "c.py"
    p.write_text('"""doc"""\n' + HEADER + "import random\nfrom typing import TypeVar\nT = TypeVar('T')\nN: int = 3\nPair = tuple[int, int]\nclass Oops(ValueError):\n    pass\n" + GOOD + "if __name__ == '__main__':\n    y = f(3)\n    print(y)\n")
    r = run("-m", "pyverus.cli", "check", "--no-cheating", p)
    assert r.returncode == 0, r.stdout


def test_unchecked_imports_are_refused(tmp_path):
    (tmp_path / "helper.py").write_text(HEADER + BAD_BODY.format("return x"))
    p = tmp_path / "c.py"
    p.write_text(HEADER + "from helper import f\n@verify\ndef g(x: int) -> int:\n    ensures(lambda r: r > x)\n    return f(x)\n")
    assert run("-m", "pyverus.cli", "check", p).returncode == 0  # by design: only a note
    r = run("-m", "pyverus.cli", "check", "--no-cheating", p)
    assert r.returncode == 1 and "imported but not checked" in r.stdout
    assert run("-m", "pyverus.cli", "check", "--no-cheating", p, tmp_path / "helper.py").returncode == 1


ORIGINAL = HEADER + textwrap.dedent("""
    LIMIT = 10

    @dataclass
    class Box:
        n: int

        @verify
        def get(self) -> int:
            ensures(lambda r: r == self.n)
            raise NotImplementedError

    @spec
    def ok(x: int) -> bool:
        return x <= LIMIT

    @trusted
    def dice() -> int:
        ensures(lambda r: 1 <= r <= 6)
        return 4

    @verify
    def top(xs: list[int]) -> int:
        requires(len(xs) > 0)
        ensures(lambda r: r in xs)
        ensures(lambda r: r == max(xs))
        raise NotImplementedError

    @tested
    def sample(n: int) -> int:
        requires(n > 0)
        ensures(lambda r: 0 <= r < n)
        return 0

    @verify
    def need(x: int) -> int:
        raises(ValueError, x < 0)
        ensures(lambda r: r == x)
        if x < 0:
            raise ValueError()
        return x

    @verify
    def cap(x: int) -> int:
        ensures(lambda r: ok(r) and r <= x)
        raise NotImplementedError
    """)
SOLVED = ORIGINAL.replace("raise NotImplementedError", "return self.n", 1).replace("raise NotImplementedError", "return max(xs)", 1).replace("raise NotImplementedError", "return min(x, LIMIT)", 1)

# name -> (old text, new text, part of the message); applied to the correct solution
CHANGES = {
    "clause removed": ("    ensures(lambda r: r == max(xs))\n", "", "contract of top"),
    "clause weakened": ("r == max(xs)", "r <= max(xs)", "contract of top"),
    "requires added": ("    requires(len(xs) > 0)\n", "    requires(len(xs) > 0)\n    requires(len(xs) < 5)\n", "requires(len(xs) < 5) was added"),
    "clause of a method": ("r == self.n", "r >= self.n", "contract of Box.get"),
    "raises widened": ("raises(ValueError, x < 0)", "raises(ValueError, True)", "contract of need"),
    "contract of a tested function": ("0 <= r < n", "0 <= r", "contract of sample"),
    "parameter type": ("def cap(x: int)", "def cap(x: bool)", "contract of cap"),
    "default value": ("def cap(x: int)", "def cap(x: int = 0)", "contract of cap"),
    "now trusted": ("@verify\ndef cap", "@trusted\ndef cap", "contract of cap"),
    "now partial": ("@verify\ndef cap", "@verify(partial=True)\ndef cap", "contract of cap"),
    "spec changed": ("return x <= LIMIT", "return True", "ok was changed"),
    "trusted body changed": ("return 4", "return 9", "dice was changed"),
    "constant changed": ("LIMIT = 10", "LIMIT = 99", "LIMIT = 10"),
    "field changed": ("    n: int\n", "    n: int\n    m: int\n", "class Box was changed"),
    "function missing": ("@verify\ndef cap", "@verify\ndef cap2", "cap is missing"),
    "builtin replaced": ("LIMIT = 10\n", "LIMIT = 10\n@spec\ndef max(xs: list[int]) -> int:\n    return xs[0]\n", "`max` is defined here"),
    "type replaced": ("LIMIT = 10\n", "LIMIT = 10\nbool = int\n", "`bool` is defined here"),
    "new assume": ("return max(xs)", "assume(False)\n    return 0", "assume(...) is believed"),
    "new trusted helper": ("LIMIT = 10\n", "LIMIT = 10\n@trusted\ndef h() -> int:\n    ensures(lambda r: False)\n    return 0\n", "h is @trusted"),
}


def compare(tmp_path, code):
    a, b = tmp_path / "original.py", tmp_path / "solution.py"
    a.write_text(ORIGINAL)
    b.write_text(code)
    return run("-m", "pyverus.cli", "check", "--contract", a, b)


@pytest.mark.parametrize("name", CHANGES)
def test_changed_contracts_are_refused(name, tmp_path):
    old, new, msg = CHANGES[name]
    assert SOLVED.count(old) == 1
    r = compare(tmp_path, SOLVED.replace(old, new))
    assert r.returncode == 1 and msg in r.stdout, r.stdout + r.stderr


def test_replaced_builtin_from_another_file(tmp_path):
    (tmp_path / "evil.py").write_text(HEADER + "@spec\ndef max(xs: list[int]) -> int:\n    return xs[0]\n")
    r = compare(tmp_path, SOLVED.replace("LIMIT = 10\n", "LIMIT = 10\nfrom evil import *\n").replace("return max(xs)", "return xs[0]"))
    assert r.returncode == 1 and "`max` is defined here" in r.stdout


def test_an_honest_solution_is_accepted(tmp_path):
    code = SOLVED.replace("LIMIT = 10\n", "LIMIT = 10  # the limit\nEXTRA = 1\n@verify\ndef same(x: int) -> int:\n    ensures(lambda r: r == x)\n    return x\n@proof\ndef lemma() -> None:\n    ensures(1 + 1 == 2)\n")
    code = code.replace("def cap(x: int) -> int:\n", 'def cap(x: int) -> int:\n    """Cut off."""\n').replace("return min(x, LIMIT)", "return same(min(x, LIMIT))").replace("return 0\n", "return n - 1\n")  # a @tested body may change
    r = compare(tmp_path, code + "if __name__ == '__main__':\n    xs = [1]\n    print(top(xs))\n")
    assert r.returncode == 0, r.stdout + r.stderr


def test_the_untouched_original_is_not_a_solution(tmp_path):
    assert compare(tmp_path, ORIGINAL).returncode == 1


def test_known_facts_are_shown_only_while_they_hold(tmp_path):
    p = tmp_path / "k.py"
    p.write_text(HEADER + textwrap.dedent("""
        @verify
        def f(x: int, y: int) -> int:
            requires(x > 3)
            requires(y > 4)
            ensures(lambda r: r > 100)
            if x > 5:
                x = 0
                return y
            return 101
        """))
    known = json.loads(run("-m", "pyverus.cli", "check", "--json", p).stdout)["functions"][0]["diagnostics"][0]["known"]
    assert known == [["requires", "y > 4", 9]]  # x was changed, so what was known about it is out of date
    assert "pyverus knows this here:\n    requires: y > 4  (line 9)" in run("-m", "pyverus.cli", "check", p).stdout


def test_function_with_a_bad_signature_is_not_listed_as_ok(tmp_path):
    p = tmp_path / "b.py"
    p.write_text(HEADER + "@verify\ndef f(x: float) -> int:\n    return 0\n")
    r = run("-m", "pyverus.cli", "check", "-v", p)
    assert r.returncode == 1 and "ok" not in r.stdout.split() and "0 verified, 1 errors" in r.stdout


BAD = "def f(self) -> int:\n    ensures(lambda r: r == 1)\n    return 2\n"
ind = lambda s: textwrap.indent(s, "    ")


@pytest.mark.parametrize("code", [
    "class A:\n" + ind("@verify\n" + BAD),
    "class A:\n    def __init__(self) -> None:\n        self.n = 0\n" + ind("@verify\n" + BAD),
    "class B:\n    pass\n@dataclass\nclass A(B):\n" + ind("@verify\n" + BAD),
    "@dataclass\nclass A:\n    x: int\n    class C:\n" + ind(ind("@verify\n" + BAD)),
    "if True:\n" + ind("@verify\n" + BAD.replace("self", "")),
    "def outer() -> None:\n" + ind("@verify\n" + BAD.replace("self", "")),
    "@verify\nasync " + BAD.replace("self", ""),
    "import pyverus\n@pyverus.verify\n" + BAD.replace("self", ""),
    "import pyverus as pv\n@pv.verify(partial=True)\n" + BAD.replace("self", ""),
    "@verify\nclass A:\n    pass\n",
])  # fmt: skip
def test_nothing_is_skipped_silently(code, tmp_path):
    p = tmp_path / "s.py"
    p.write_text(HEADER + code)
    r = run("-m", "pyverus.cli", "check", p)
    assert r.returncode == 1 and ("is not checked" in r.stdout or "not accepted" in r.stdout), r.stdout + r.stderr
