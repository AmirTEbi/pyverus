"""Two names for one mutable object: each program takes something out of `e` in some way, changes
it, and claims that `e` stayed the same. Python decides whether that is true."""
import copy

import pytest
from util import check

START = "[[], [7]]"
# name -> expression whose value may share a list with e (or with d = {0: e-like list})
TAKE = {
    "index": "e[0]", "negative index": "e[-1]", "slice": "e[0:1]", "all": "e", "copy": "e.copy()", "list": "list(e)", "deepcopy": "deepcopy(e)",
    "plus": "e + [[1]]", "times": "[e[0]] * 2", "in a list": "[e]", "tuple": "(e, 1)", "part in a tuple": "(1, e[0])", "in a dict": "{1: e[0]}",
    "ternary": "e[0] if e else [1]", "ternary other": "[1] if not e else e[0]", "comprehension": "[x for x in e]", "comprehension copies": "[x.copy() for x in e]",
    "comprehension enumerate": "[p for p in enumerate(e)]", "comprehension index": "[e[i] for i in range(2)]", "comprehension pairs": "[(1, x) for x in e]",
    "sorted": "sorted(e, key=lambda x: len(x))", "sorted generator": "sorted((x for x in e), key=lambda x: len(x))", "min": "min(e, key=lambda x: len(x))", "max default": "max(e, key=lambda x: len(x), default=[1])",
    "max of two": "max(e[0], e[1], key=lambda x: len(x))", "reversed": "list(reversed(e))", "enumerate": "list(enumerate(e))", "zip": "list(zip(e, e))", "backwards": "e[::-1]", "deque": "deque(e)",
    "dict get": "d.get(0, [1])", "dict index": "d[0]", "dict values": "list(d.values())", "dict items": "list(d.items())", "dict values comprehension": "[v for v in d.values()]", "dict items comprehension": "[p for p in d.items()]",
    "dict key comprehension": "[d[k] for k in d]", "dict sorted": "sorted(d.items(), key=lambda p: p[0])", "dict min": "min(d.items(), key=lambda p: p[0])", "dict copy": "d.copy()", "dict of dict": "dict(d)",
    "field": "w.e", "field part": "w.e[0]", "object": "w", "class": "H(e)", "class part": "H([e[0]])", "function": "same(e)", "walrus": "(z := e[0])", "setdefault": "d.setdefault(0, [])", "pop": "e.pop()",
}  # fmt: skip
LOOPS = {
    "for": ("x", "e"), "for enumerate": ("p", "enumerate(e)"), "for enumerate parts": ("i, x", "enumerate(e)"), "for zip": ("p", "zip(e, e)"), "for zip parts": ("x, y", "zip(e, e)"),
    "for nested": ("p", "enumerate(zip(e, e))"), "for nested parts": ("i, p", "enumerate(zip(e, e))"), "for two sources": ("p", "zip(e, d.keys())"), "for zip two": ("p", "zip(e, w.e)"), "for items": ("p", "d.items()"), "for items parts": ("k, x", "d.items()"), "for values": ("x", "d.values()"),
    "for reversed": ("x", "reversed(e)"), "for field": ("x", "w.e"), "for deque": ("x", "deque(e)"),
}  # fmt: skip
CHANGE = ["{q}.append(1)", "{q}[0].append(1)", "{q}[1].append(1)", "{q}[0][1].append(1)", "{q}[1][1].append(1)", "{q}[1][0].append(1)", "{q}.e[0].append(1)", "{q} += [1]", "{q}[0][0] = 5"]
WATCH = {"e": START, "d": "{0: [], 1: [7]}", "w.e": "[[], [8]]"}
PRE = """
from collections import deque
@dataclass
class W:
    e: list[list[int]]
class H:
    @verify
    def __init__(self, e: list[list[int]]) -> None:
        requires(len(e) > 0)
        ensures(self.e == e)
        self.e: list[list[int]] = deepcopy(e)
@verify
def same(e: list[list[int]]) -> list[list[int]]:
    ensures(lambda r: r == e)
    return deepcopy(e)
@verify
def f() -> None:
    e: list[list[int]] = [[], [7]]
    d: dict[int, list[int]] = {0: [], 1: [7]}
    w = W([[], [8]])
"""


def programs(kind, name):
    if kind == "take":
        for c in CHANGE:
            yield [f"q = {TAKE[name]}", c.format(q="q")]
            yield [f"q = {TAKE[name]}", "r = q", c.format(q="r")]
            yield [f"q = ({TAKE[name]}, 0)", "r = q[0]", c.format(q="r")]
        yield [f"({TAKE[name]}).append(1)"]
        return
    target, src = LOOPS[name]
    for v in target.split(", "):
        for c in CHANGE:
            yield [f"for {target} in {src}:", "    " + c.format(q=v)]
            yield [f"for {target} in {src}:", f"    q = {v}", "    " + c.format(q="q")]
            yield [f"q = {v}0", f"for {target} in {src}:", f"    q = {v}", c.format(q="q")]
            yield [f"for {target} in {src}:", f"    q = [{v}]", "    " + c.format(q="q[0]")]


def changed(lines):
    """-> the watched values that Python changed, or None if it raised"""
    import collections
    from dataclasses import dataclass

    @dataclass
    class W:
        e: list

    ns = dict(e=[[], [7]], d={0: [], 1: [7]}, w=W([[], [8]]), deepcopy=copy.deepcopy, deque=collections.deque, H=lambda e: W(copy.deepcopy(e)), same=copy.deepcopy)
    ns |= {f"{v}0": None for v in "xyikp"}
    try:
        exec("\n".join(lines), ns)
    except Exception:
        return None
    return [k for k, v in WATCH.items() if eval(k, ns) != eval(v)]


@pytest.mark.parametrize("kind,name", [("take", n) for n in TAKE] + [("loop", n) for n in LOOPS])
def test_change_is_noticed(tmp_path, kind, name):
    n = 0
    for lines in programs(kind, name):
        for k in changed(lines) or []:
            if any("0" == x[-1] and x.startswith("q = ") for x in lines):
                lines = lines[1:]
            code = PRE + "".join(f"    {x}\n" for x in lines) + f"    assert {k} == {WATCH[k]}\n"
            ok, _ = check(tmp_path, code, timeout=1)
            assert not ok, "proved something false:\n" + code
            n += 1


def test_the_starting_point_is_accepted(tmp_path):
    """Otherwise everything above would be refused for an unrelated reason."""
    ok, msgs = check(tmp_path, PRE + "".join(f"    assert {k} == {v}\n" for k, v in WATCH.items()))
    assert ok, msgs


def test_enough_programs_change_something():
    count = lambda kind, names: sum(bool(changed(p)) for n in names for p in programs(kind, n))
    assert count("take", TAKE) > 150 and count("loop", LOOPS) > 100
