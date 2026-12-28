"""The command line, and what happens when verified code is simply run."""
import json
import subprocess
import sys

from util import HEADER, ROOT


def run(*args, **kw):
    return subprocess.run([sys.executable, *map(str, args)], capture_output=True, text=True, **kw)


def test_exit_codes_and_json(tmp_path):
    good, bad = tmp_path / "good.py", tmp_path / "bad.py"
    good.write_text(HEADER + "@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r > x)\n    return x + 1\n")
    bad.write_text(HEADER + "@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r > x)\n    return x\n")
    assert run("-m", "pyverus.cli", "check", good).returncode == 0
    r = run("-m", "pyverus.cli", "check", good, bad, "-j", 2)
    assert r.returncode == 1 and "1 verified, 1 errors" in r.stdout and "possible counterexample" in r.stdout
    j = json.loads(run("-m", "pyverus.cli", "check", "--json", bad).stdout)
    assert not j["ok"] and j["functions"][0]["diagnostics"][0]["line"] == 8


def test_contradictory_requirements_are_reported(tmp_path):
    p = tmp_path / "v.py"
    p.write_text(HEADER + "@verify\ndef f(x: int) -> int:\n    requires(x > 0 and x < 0)\n    ensures(False)\n    return x\n")
    assert "contradict" in run("-m", "pyverus.cli", "check", p).stdout


def test_erased_examples_behave_the_same():
    for p in sorted((ROOT / "examples").glob("0*.py")):
        plain = run("-m", "pyverus.cli", "erase", p).stdout
        for word in ("pyverus", "requires(", "ensures(", "invariant(", "assert"):
            assert not any(word in line for line in plain.splitlines() if '"""' not in line), (p, word)
        a, b = run(p), run("-c", plain)
        assert a.returncode == b.returncode == 0, a.stderr + b.stderr
        assert a.stdout == b.stdout


def test_ghost_code_costs_nothing_and_keeps_line_numbers(tmp_path):
    p = tmp_path / "r.py"
    p.write_text(HEADER + "@verify\ndef f(xs: list[int]) -> int:\n    requires(1 // 0 == 5)\n    for x in xs:\n        invariant(undefined_name)\n    assert False\n    return xs[99]\nf([1])\n")
    r = run(p)
    assert "IndexError" in r.stderr and "line 12" in r.stderr
