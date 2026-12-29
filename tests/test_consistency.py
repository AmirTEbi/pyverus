"""If the facts we collect were contradictory, everything would be "proved". Check they are not."""
import z3
import pytest
from test_classes import GOOD, TOP
from util import HEADER, ROOT

from pyverus.frontend import Module
from pyverus.solve import make_solver
from pyverus.vcgen import FALSE, Verifier

FILES = sorted((ROOT / "examples").glob("0*.py"))
CASES = [(p, f.name) for p in FILES for f in Module(p).functions]


@pytest.mark.parametrize("path,name", CASES, ids=[f"{p.stem}-{n}" for p, n in CASES])
def test_facts_do_not_prove_false(path, name):
    consistent(path, name)


@pytest.mark.parametrize("program", GOOD)
def test_new_features_do_not_prove_false(program, tmp_path):
    p = tmp_path / "case.py"
    p.write_text(HEADER + TOP + GOOD[program] + "\n")
    for f in Module(p).functions:
        consistent(p, f.name)


def consistent(path, name):
    v = Verifier(next(f for f in Module(path).functions if f.name == name))
    v.run()
    s = make_solver(v.w.axioms, 1000)
    assert s.check() != z3.unsat
    for o in v.obs:
        if o.goal.eq(FALSE):
            continue  # "this point is unreachable": the facts are meant to be contradictory
        s.push()
        s.add(*o.facts)
        assert s.check() != z3.unsat, f"contradictory facts at line {o.node.lineno}: {o.msg}"
        s.pop()
