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


CHECKED = """
@verify
def half(x: int, ys: list[int]) -> int:
    requires(x > 0 and forall(lambda i: i == i))
    return x // 2

@trusted
def dice() -> int:
    ensures(lambda r: 1 <= r <= 6)
    return 7
"""


def test_runtime_checks_are_opt_in(tmp_path):
    p = tmp_path / "m.py"
    p.write_text(HEADER + CHECKED)
    env = lambda v: {"PYTHONPATH": str(tmp_path), "PYVERUS_CHECK": v}
    call = lambda expr, v: run("-c", f"import m; print({expr})", env=env(v))
    assert call("m.half(-2, [])", "0").stdout.strip() == "-1"
    assert call("m.half(8, [1])", "1").stdout.strip() == "4"
    assert "the caller broke `requires(x > 0)`" in call("m.half(-2, [])", "1").stderr
    assert "argument x=2.0 is not a int" in call("m.half(2.0, [])", "1").stderr
    assert "argument ys=[1.5]" in call("m.half(2, [1.5])", "1").stderr
    assert "broke its promise" in call("m.dice()", "1").stderr


def test_examples_run_with_checks_on():
    import os

    for p in sorted((ROOT / "examples").glob("0*.py")):
        r = run(p, env={**os.environ, "PYVERUS_CHECK": "1"})
        assert r.returncode == 0 and r.stdout == run(p).stdout, r.stderr


def test_short_output_and_version(tmp_path):
    import pyverus

    p = tmp_path / "s.py"
    p.write_text(HEADER + "@verify\ndef f(x: int) -> int:\n    ensures(lambda r: r > x)\n    return x\n")
    r = run("-m", "pyverus", "check", "--short", p)
    assert r.stdout.startswith(f"{p}:8:5: error: postcondition")
    assert run("-m", "pyverus", "--version").stdout.strip() == f"pyverus {pyverus.__version__}"
    assert f"## {pyverus.__version__} " in (ROOT / "CHANGELOG.md").read_text()
