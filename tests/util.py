import textwrap
from pathlib import Path

from pyverus.cli import check_file

ROOT = Path(__file__).parent.parent
HEADER = "from __future__ import annotations\nfrom dataclasses import dataclass, field\nfrom copy import deepcopy\nfrom pyverus import *\n"


def check(tmp_path, code, timeout=5.0):
    """-> (ok, all messages)"""
    p = tmp_path / "case.py"
    p.write_text(HEADER + textwrap.dedent(code))
    diags, results = check_file(p, timeout)
    msgs = [d.msg for d in diags] + [d.msg for r in results for d in r.diagnostics if d.kind != "warning"]
    return not msgs, msgs
