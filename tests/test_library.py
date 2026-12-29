"""The contracts in pyverus/contracts are believed. Here each is tried on the real function."""
import pytest
from util import ROOT

from pyverus import runtime
from pyverus.frontend import LIBRARY, FuncInfo, Module
from pyverus.testing import run_tests

FILES = sorted((ROOT / "src/pyverus/contracts").glob("[a-z]*.py"))
CASES = [(p, f.name) for p in FILES for f in Module(p).functions]


def test_every_library_module_has_a_file():
    assert {p.stem for p in FILES} == LIBRARY


@pytest.mark.parametrize("path,name", CASES, ids=[f"{p.stem}.{n}" for p, n in CASES])
def test_contract_is_true_of_the_real_function(path, name):
    import importlib

    m = importlib.import_module(f"pyverus.contracts.{path.stem}")
    fn = getattr(m, name)
    fn.__annotations__ = {k: v for k, v in fn.__annotations__.items()}
    for p in getattr(fn, "__type_params__", ()):  # try T with int
        fn.__annotations__ = {k: list[int] if str(v) == "list[T]" else int if v is p else v for k, v in fn.__annotations__.items()}
    r = run_tests(fn, 400)
    assert r.ok and r.inputs > 40, r
