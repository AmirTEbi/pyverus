"""`pyverus test`: broken NumPy, pandas and plain Python must be caught, correct code must pass."""
import json
import subprocess
import sys

import pytest
from util import ROOT, check

HEADER = """from typing import Annotated, Literal
from dataclasses import dataclass
import datetime
import numpy as np
import pandas as pd
from hypothesis import strategies as st
from pyverus import *
from pyverus.inputs import *
"""
X, XM, V1 = 'Annotated[np.ndarray, array("n", "m")]', 'Annotated[np.ndarray, array("m")]', 'Annotated[np.ndarray, array("n")]'
DF = 'Annotated[pd.DataFrame, columns({"k": str, "v": float, "c": int})]'


def run(tmp_path, code, n=200, limit=2.0):
    from pyverus import testing

    p = tmp_path / f"case_{abs(hash(code))}.py"
    p.write_text(HEADER + code)
    return [testing.run_tests(f, n, limit) for f in testing.load(p)]


# (name, code, part of the message)
BROKEN = [
    ("nan", f"@tested\ndef f(x: {X}) -> {X}:\n    requires(len(x) > 0)\n    ensures(lambda r: np.isfinite(r).all())\n    return x / x.std(axis=0)", "promise is broken"),
    ("empty_mean", f"@tested\ndef f(x: {V1}) -> float:\n    ensures(lambda r: r == r)\n    return x.mean()", "promise is broken"),
    ("transposed", f"@tested\ndef f(x: {X}, y: {XM}) -> {V1}:\n    return x.T @ y", "raises ValueError"),
    ("wrong_shape", f"@tested\ndef f(x: {X}) -> {V1}:\n    return x.sum(axis=0)", "annotation promises (n)"),
    ("wrong_dtype", f"@tested\ndef f(x: {V1}) -> Annotated[np.ndarray, array('n', dtype=int)]:\n    return x * 2", "promises int64"),
    ("changes_array", f"@tested\ndef f(x: {V1}) -> {V1}:\n    x += 1\n    return x", "`x` was changed"),
    ("changes_through_view", f"@tested\ndef f(x: {X}) -> None:\n    y = x[:, :1]\n    y *= 2", "`x` was changed"),
    ("changes_table", f"@tested\ndef f(df: {DF}) -> pd.DataFrame:\n    df['w'] = df['v'] * 2\n    return df", "`df` was changed"),
    ("changes_index", f"@tested\ndef f(df: {DF}) -> None:\n    df.index = df.index + 1", "`df` was changed"),
    ("changes_nested", "@tested\ndef f(d: dict[str, list[int]]) -> None:\n    for v in d.values():\n        v.append(1)", "`d` was changed"),
    ("changes_then_raises", "@tested\ndef f(xs: list[int]) -> None:\n    raises(ValueError, len(xs) >= 0)\n    xs.append(1)\n    raise ValueError", "`xs` was changed"),
    ("modifies_other", "@tested\ndef f(a: list[int], b: list[int]) -> None:\n    modifies(a)\n    b.append(1)", "`b` was changed"),
    ("label_index", f"@tested\ndef f(df: {DF}) -> float:\n    requires(len(df) > 0)\n    return df['v'][0]", "KeyError"),
    ("merge_multiplies", f"@tested\ndef f(a: {DF}, b: {DF}) -> pd.DataFrame:\n    ensures(lambda r: len(r) == len(a))\n    return a.merge(b, on='k', how='left')", "promise is broken"),
    ("groupby_drops_missing", "@tested\ndef f(df: Annotated[pd.DataFrame, columns({'k': str, 'v': float}, missing=True)]) -> int:\n    ensures(lambda r: r == len(df))\n    return int(df.groupby('k').size().sum())", "promise is broken"),
    ("missing_column", f"@tested\ndef f(df: {DF}) -> Annotated[pd.DataFrame, columns({{'z': int}})]:\n    return df", "no column 'z'"),
    ("column_type", f"@tested\ndef f(df: {DF}) -> Annotated[pd.DataFrame, columns({{'c': int}})]:\n    return df.assign(c=df['c'] / 2)", "column 'c'"),
    ("wrong_type", "@tested\ndef f(x: int) -> int:\n    return x / 2", "is not a int"),
    ("optional", "@tested\ndef f(xs: list[int]) -> int:\n    return xs[0] if xs else None", "is not a int"),
    ("crash", "@tested\ndef f(a: int, b: int) -> float:\n    return a / b", "ZeroDivisionError"),
    ("exit", "@tested\ndef f(a: int) -> None:\n    exit()", "SystemExit"),
    ("raises_outside", "@tested\ndef f(a: int) -> float:\n    raises(ZeroDivisionError, a == 1)\n    return 1 / a", "outside the condition"),
    ("raises_uses_entry_values", "@tested\ndef f(xs: list[int]) -> None:\n    modifies(xs)\n    raises(ValueError, len(xs) == 7)\n    xs[:] = [0] * 7\n    raise ValueError", "outside the condition"),
    ("old", "@tested\ndef f(xs: list[int]) -> None:\n    modifies(xs)\n    ensures(len(xs) == len(old(xs)))\n    xs.append(1)", "promise is broken"),
    ("permutation", "@tested\ndef f(xs: list[int]) -> list[int]:\n    ensures(lambda r: permutation(r, xs))\n    return sorted(set(xs))", "promise is broken"),
    ("spec_function", "@spec\ndef fac(n: int) -> int:\n    decreases(n)\n    return 1 if n <= 0 else n * fac(n - 1)\n@tested\ndef f(n: Annotated[int, between(0, 8)]) -> int:\n    ensures(lambda r: r == fac(n))\n    return n * n", "promise is broken"),
    ("own_assert", "@tested\ndef f(x: int) -> int:\n    assert x < 3\n    return x", "AssertionError"),
    ("dataclass", "@dataclass\nclass P:\n    a: int\n    b: list[float]\n@tested\ndef f(p: P) -> float:\n    ensures(lambda r: r >= 0)\n    return sum(p.b)", "promise is broken"),
    ("ambiguous", f"@tested\ndef f(x: {V1}) -> None:\n    ensures(x >= x)", "use .all() or .any()"),
    ("endless", "@tested\ndef f(n: int) -> None:\n    while n != 0:\n        n -= 1", "still running"),
    ("random", "import random\nR = random.SystemRandom()\n@tested\ndef f(n: int) -> int:\n    ensures(lambda r: r > 0)\n    return R.randint(0, 1)", "different outcomes|promise is broken"),
    # ---- nothing may pass because nothing was tested
    ("impossible_requires", "@tested\ndef f(n: int) -> int:\n    requires(n > 0 and n < 0)\n    return n", "nothing was tested"),
    ("impossible_requires_no_params", "@tested\ndef f() -> int:\n    requires(False)\n    return 1", "nothing was tested"),
    ("requires_crashes", "@tested\ndef f(xs: list[int]) -> int:\n    requires(xs[0] > 0)\n    return 1", "requires clause cannot be evaluated"),
    ("no_shape", "@tested\ndef f(x: np.ndarray) -> int:\n    return 1", "shape is not known"),
    ("no_columns", "@tested\ndef f(x: pd.DataFrame) -> int:\n    return 1", "columns are not known"),
    ("no_annotation", "@tested\ndef f(x) -> int:\n    return 1", "needs a type annotation"),
    ("unknown_type", "class A:\n    pass\n@tested\ndef f(x: A) -> int:\n    return 1", "does not know how to generate"),
    ("forall", "@tested\ndef f(x: int) -> int:\n    ensures(forall(lambda i: i == i))\n    return 1", "infinitely many"),
    ("nested_contract", "@tested\ndef f(x: int) -> int:\n    if x:\n        ensures(lambda r: r == 5)\n    return 1", "top of the function"),
    ("method", "@dataclass\nclass A:\n    x: int\n    @tested\n    def f(self) -> int:\n        return 1", "not methods"),
]  # fmt: skip


@pytest.mark.parametrize("code,expect", [c[1:] for c in BROKEN], ids=[c[0] for c in BROKEN])
def test_broken_code_is_caught(tmp_path, code, expect):
    (o,) = run(tmp_path, code)
    assert not o.ok, "a broken function passed"
    assert any(e in o.msg for e in expect.split("|")), o.msg


FINE = {
    "types": "import enum\nclass C(enum.Enum):\n    A = 1\n    B = 2\n@tested\ndef f(a: int | None, b: Literal['x', 'y'], c: C, d: tuple[int, str], e: dict[str, float], g: set[int], h: datetime.datetime, i: bool, *, j: np.float32) -> tuple[int, ...]:\n    ensures(lambda r: len(r) == 2)\n    assert b in ('x', 'y') and isinstance(c, C) and isinstance(j, np.float32)\n    return (1, 2)",
    "between": "@tested\ndef f(p: Annotated[float, between(0, 1)], n: Annotated[int, between(500, 600)]) -> Annotated[float, between(0, 600)]:\n    ensures(500 <= n <= 600 and 0 <= p <= 1)\n    return p * n",
    "strategy": "@tested\ndef f(x: Annotated[int, st.integers(10**9, 10**9 + 5)]) -> bool:\n    ensures(lambda r: r)\n    return x >= 10**9",
    "shapes_agree": f"@tested\ndef f(x: {X}, w: {XM}) -> {V1}:\n    ensures(lambda r: len(r) == x.shape[0])\n    return x @ w",
    "fixed_shape": "@tested\ndef f(x: Annotated[np.ndarray, array(3, 'k', dtype=np.int8, low=0)]) -> Annotated[np.ndarray, array('k', dtype=int)]:\n    ensures(x.dtype == np.int8 and (x >= 0).all())\n    return x.sum(axis=0)",
    "nan_equal": f"@tested\ndef f(x: Annotated[np.ndarray, array('n', nan=True)]) -> {V1}:\n    ensures(lambda r: not np.isnan(r).any())\n    return np.nan_to_num(x)",
    "modifies": f"@tested\ndef f(x: {V1}) -> None:\n    modifies(x)\n    ensures((x == old(x) * 2).all())\n    x *= 2",
    "raises": "@tested\ndef f(d: dict[str, int], k: str) -> int:\n    raises(KeyError, k not in d)\n    ensures(lambda r: k in d and r == d[k])\n    return d[k]",
    "implies_is_lazy": "@tested\ndef f(xs: list[int]) -> int | None:\n    ensures(lambda r: implies(len(xs) > 0, r == xs[0]) and iff(r is None, not xs))\n    return xs[0] if xs else None",
    "table": f"@tested\ndef f(df: {DF}) -> {DF}:\n    ensures(lambda r: (r['v'] >= 0).all() and len(r) <= len(df))\n    return df[df['v'] >= 0].reset_index(drop=True)",
    "dates": "@tested\ndef f(df: Annotated[pd.DataFrame, columns({'t': datetime.datetime})]) -> pd.Series:\n    ensures(lambda r: r.between(1990, 2050).all())\n    return df['t'].dt.year",
    "series": "@tested\ndef f(s: pd.Series) -> float:\n    ensures(lambda r: r >= 0)\n    return s.abs().sum()",
    "numpy_numbers": "@tested\ndef f(xs: list[int]) -> int:\n    ensures(lambda r: r == sum(xs))\n    return np.array(xs, dtype=int).sum()",
    "no_params": "@tested\ndef f() -> int:\n    ensures(lambda r: r == 1)\n    return 1",
    "calls_and_prints": "import functools\n@functools.lru_cache\ndef h(x):\n    return x + 1\n@tested\ndef f(x: int = 3) -> int:\n    ensures(lambda r: r == x + 1)\n    print('noise')\n    return h(x)",
}  # fmt: skip


@pytest.mark.parametrize("name", FINE)
def test_correct_code_passes(tmp_path, name):
    (o,) = run(tmp_path, FINE[name])
    assert o.ok and o.inputs > 0, o


def test_every_kind_of_input_is_reached(tmp_path):
    """Empty and non-empty, ties, gaps in the index: otherwise mistakes would go unnoticed."""
    for goal in ("len(x) == 0", "len(x) == 5", "x.shape[1] == 0 and len(x) > 0", "len(x) > 1 and x[0, :1].sum() == x[1, :1].sum() != 0", "(x > 1000).any()", "(x < 0).any()"):
        assert not run(tmp_path, f"@tested\ndef f(x: {X}) -> None:\n    ensures(not ({goal}))")[0].ok, goal
    for goal in ("len(d) == 0", "d['k'].duplicated().any()", "list(d.index) != list(range(len(d)))", "len(d) > 1 and (d['v'] == d['v'].iloc[0]).all()"):
        assert not run(tmp_path, f"@tested\ndef f(d: {DF}) -> None:\n    ensures(not ({goal}))")[0].ok, goal


def test_command_line(tmp_path):
    p = tmp_path / "cli_case.py"
    p.write_text(HEADER + "@tested\ndef good(x: int) -> int:\n    ensures(lambda r: r > x)\n    return x + 1\n@tested\ndef bad(x: int) -> int:\n    ensures(lambda r: r != 2)\n    return x\n")
    go = lambda *a: subprocess.run([sys.executable, "-m", "pyverus", "test", *a, str(p)], capture_output=True, text=True)
    r = go("-v")
    assert r.returncode == 1 and "x = 2" in r.stdout and "1 passed (tested, not proved), 1 failed" in r.stdout
    assert go("-f", "good").returncode == 0 and go("-f", "nothing").returncode == 1
    assert go("--short").stdout.startswith(f"{p}:15:23: error: bad: this promise is broken")
    assert [f["ok"] for f in json.loads(go("--json").stdout)["functions"]] == [True, False]
    r = subprocess.run([sys.executable, "-m", "pyverus", "check", str(p)], capture_output=True, text=True)
    assert r.returncode == 0 and "0 verified" in r.stdout and "not proved, only tested" in r.stdout and "good, bad" in r.stdout and "believed" not in r.stdout


def test_verified_code_and_tested_functions(tmp_path):
    call = "@tested\ndef t(x: int) -> int:\n    requires(x > 0)\n    ensures(lambda r: r > x)\n    return x + 1\n@verify\ndef f(x: int) -> int:\n    requires(x > {})\n    ensures(lambda r: r > {})\n    return t(x)"
    assert check(tmp_path, call.format(0, "x"))[0]
    assert "precondition" in check(tmp_path, call.format(-1, "x"))[1][0]
    assert "postcondition" in check(tmp_path, call.format(0, "x + 1"))[1][0]
    ok, msgs = check(tmp_path, "@tested\ndef t(x: float) -> int:\n    return 1\n@verify\ndef f() -> int:\n    return t(1)")
    assert not ok and "floats are not supported" in msgs[0]


def test_example_passes():
    r = subprocess.run([sys.executable, "-m", "pyverus", "test", str(ROOT / "examples/08_numpy_pandas.py")], capture_output=True, text=True)
    assert r.returncode == 0 and "5 passed" in r.stdout, r.stdout


def test_normal_runs_keep_asserts_and_can_check_contracts(tmp_path):
    p = tmp_path / "m2.py"
    p.write_text(HEADER + f"@tested\ndef f(x: {V1}) -> float:\n    requires(x.ndim == 1)\n    ensures(lambda r: r > 0)\n    assert len(x) < 3\n    return x.sum()\n")
    call = lambda e, v: subprocess.run([sys.executable, "-c", f"import m2, numpy as np; print({e})"], capture_output=True, text=True, env={"PYTHONPATH": str(tmp_path), "PYVERUS_CHECK": v})
    assert call("m2.f(np.array([-1.0]))", "0").stdout.strip() == "-1.0"
    assert "AssertionError" in call("m2.f(np.zeros(5))", "0").stderr
    assert "the caller broke `requires(x.ndim == 1)`" in call("m2.f(np.zeros((1, 1)))", "1").stderr
    assert "@tested function broke its promise" in call("m2.f(np.array([-1.0]))", "1").stderr
