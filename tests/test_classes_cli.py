"""Classes, rules and library contracts on the command line: check, test, audit, erase, run-time checks."""
import pytest
from test_audit import go
from test_cli import run
from test_classes import BOX
from util import HEADER, check

TOP = HEADER + "from collections import Counter, deque\nfrom collections.abc import Iterable, Sequence\n"


def write(tmp_path, code, name="c.py"):
    p = tmp_path / name
    p.write_text(TOP + code)
    return p


def test_library_contracts_are_listed_and_are_no_cheating(tmp_path):
    p = write(tmp_path, "from math import isqrt\n@verify\ndef f(n: int) -> int:\n    requires(n >= 0)\n    ensures(lambda r: r * r <= n)\n    return isqrt(n)\n")
    r = run("-m", "pyverus.cli", "check", "--no-cheating", p)
    assert r.returncode == 0 and "believed without proof: math" in r.stdout


def test_a_local_file_hides_the_library(tmp_path):
    """Python would import the local math-like file, so our contract would be about other code."""
    (tmp_path / "heapq.py").write_text("def heappop(h):\n    return 0\n")
    p = write(tmp_path, "from heapq import heappop\n@verify\ndef f() -> int:\n    h = [1]\n    x = heappop(h)\n    return x\n")
    r = run("-m", "pyverus.cli", "check", p)
    assert r.returncode == 1 and "no contract" in r.stdout or "not verified" in r.stdout, r.stdout


def test_new_rules_are_refused_by_contract(tmp_path):
    """A rule is assumed about arguments, so adding one is like adding a `requires`."""
    old = write(tmp_path, BOX, "original.py")
    new = write(tmp_path, BOX + "    @rule\n    def big(self) -> bool:\n        return self.n >= 0 and True\n", "solution.py")
    assert run("-m", "pyverus.cli", "check", "--contract", old, old).returncode == 0
    r = run("-m", "pyverus.cli", "check", "--contract", old, new)
    assert r.returncode == 1 and "big is a new @rule" in r.stdout
    new.write_text(old.read_text().replace("return self.n >= 0", "return self.n >= -1"))
    assert run("-m", "pyverus.cli", "check", "--contract", old, new).returncode == 1


def test_short_method_name(tmp_path):
    p = write(tmp_path, BOX)
    r = run("-m", "pyverus.cli", "check", "-v", "-f", "add", p)
    assert r.returncode == 0 and "Box.add" in r.stdout and "__init__" not in r.stdout


def test_counterexamples_are_small(tmp_path):
    p = write(tmp_path, "@verify\ndef f(xs: list[int], a: int) -> int:\n    requires(len(xs) > 1)\n    ensures(lambda r: r > a)\n    return a + xs[0] - xs[1]\n")
    out = run("-m", "pyverus.cli", "check", p).stdout
    line = next(x for x in out.splitlines() if x.strip().startswith("xs = "))
    assert len(eval(line.split("=")[1])) <= 3 and all(abs(x) < 100 for x in eval(line.split("=")[1])), line


def test_note_about_rules_is_short(tmp_path):
    p = write(tmp_path, BOX + "@verify\ndef f(b: Box) -> None:\n    assert b.n > 0\n")
    assert "@rule of Box for: b  (" in run("-m", "pyverus.cli", "check", p).stdout


def test_errors_in_a_class_do_not_crash(tmp_path):
    for bad in ("        self.x: Literal[1] = 1", "        self.x = [1]", "        self.__x = 1"):
        code = f"class A:\n    @verify\n    def __init__(self) -> None:\n{bad}\n    @verify\n    def g(self, o: 'A') -> int:\n        return 1\n@verify\ndef f(a: A) -> None:\n    b = A()\n"
        ok, msgs = check(tmp_path, code)
        assert not ok and not any("internal" in m for m in msgs), msgs


def test_erase_keeps_property_and_staticmethod(tmp_path):
    p = write(tmp_path, BOX + "    @property\n    @verify\n    def a(self) -> int:\n        return 1\n    @staticmethod\n    @verify\n    def b() -> int:\n        return 2\nprint(Box(1).a + Box.b())\n")
    out = run("-m", "pyverus.cli", "erase", p).stdout
    assert "@property" in out and "@staticmethod" in out and "rule" not in out and run("-c", out).stdout == "3\n"


def test_runtime_checks_know_the_abstract_types(tmp_path):
    import os

    p = write(tmp_path, "import sys\n@verify\ndef f(xs: Sequence[int], q: deque[int], c: Counter[str]) -> int:\n    return len(xs)\nf([1], deque([1]), Counter('a'))\nf(eval(sys.argv[1]), deque(), Counter())\n")
    env = {**os.environ, "PYVERUS_CHECK": "1"}
    assert run(p, "[2]", env=env).returncode == 0
    assert "ContractError" in run(p, "{2}", env=env).stderr


@pytest.mark.parametrize("code,name,verdict", [
    (BOX, "Box.add", "weak"),  # it does not say that self.items stays the same
    (BOX.replace("old(self.n) + k)", "old(self.n) + k and self.items == old(self.items))"), "Box.add", "exact"),
    (BOX.replace("ensures(self.n == old(self.n) + k)", "ensures(self.n >= k)"), "Box.add", "weak"),
    ("@verify\ndef f(q: deque[int]) -> None:\n    modifies(q)\n    q.append(1)\n", "f", "weak"),
    ("@verify\ndef f(q: deque[int]) -> None:\n    modifies(q)\n    ensures(list(q) == list(old(q)) + [1])\n    q.append(1)\n", "f", "exact"),
])  # fmt: skip
def test_audit(tmp_path, code, name, verdict):
    a = go(tmp_path, "from collections import deque\n" + code, name)
    assert a.verdict == verdict, a
