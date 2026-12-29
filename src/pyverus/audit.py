"""`pyverus audit`: is a contract strong enough to say what the function should do?

A proof is only as good as its contract. Two questions are asked about each @verify function:

1. Can it be proved that the contract allows only one outcome? Then it leaves nothing open.
2. If not: change the code on purpose. If the changed code still verifies, and gives a different
   result for some input, then the contract does not tell right from wrong for that input.

The first question is a proof. The second finds gaps but cannot show that there are none."""
from __future__ import annotations

import ast
import copy
import dataclasses
import time

import z3

from .frontend import Builtin, FuncInfo, Module, Unsupported
from .runtime import Eraser
from .solve import check_one, code, location, make_solver, verify_function
from .typesys import *
from .vcgen import Verifier

SHOWN = 2  # examples to show for one function
BUDGET = 60  # seconds for one function


@dataclasses.dataclass
class Change:
    what: str
    line: int
    values: list  # an input for which it matters [(name, text)]
    before: str
    now: str


@dataclasses.dataclass
class Audit:
    name: str
    path: str
    line: int
    col: int
    end_col: int
    source: str
    verdict: str = "no gap"  # exact | no gap | unclear | weak | unproved
    msg: str = ""
    tried: int = 0
    seconds: float = 0.0
    changes: list = dataclasses.field(default_factory=list)
    notes: list = dataclasses.field(default_factory=list)


def audit_job(job):
    path, name, timeout, limit = job
    m = Module(path)
    return audit(next(f for f in m.functions if f.name == name), timeout, limit)


def audit(f: FuncInfo, timeout=1.0, limit=40) -> Audit:
    start = time.time()
    out = Audit(f.name, *location(f.module, f.node))
    try:
        _audit(f, timeout, limit, out)
    except Exception as e:  # never report a contract as fine because of a bug here
        out.verdict, out.msg = "unproved", f"internal error in pyverus ({type(e).__name__}: {e}); this contract was NOT audited"
    out.seconds = time.time() - start
    return out


def _audit(f, timeout, limit, out):
    r = verify_function(f, max(timeout, 10))
    if not r.ok:
        out.verdict, out.msg = "unproved", "it does not verify; run `pyverus check` first"
        return
    if r.empty:
        out.verdict, out.msg = "weak", "its requirements contradict each other, so it can never be called"
        return
    silent = f.ret == NONE and not f.modifies
    if not f.ensures and not silent:
        out.verdict = "weak"
        out.msg = "it has no ensures(...), so it promises nothing about " + ("its result" if f.ret != NONE else f"what happens to {', '.join(f.modifies)}")
        return
    if r.assumes:
        out.notes.append("it contains assume(...), so changed code may be accepted because of that")
    exact = silent or only_one_outcome(f, timeout)
    if exact and not f.raises:
        out.verdict = "exact"
        return
    runner, seen, unsure = None, {plain(f, f.node)}, 0
    hard = not proved(f, timeout, False)  # does the original need nonlinear reasoning?
    end = time.time() + BUDGET
    for what, node, changed in changes(f):
        text = plain(f, changed)
        if text in seen:  # only annotations were changed, or nothing at all
            continue
        seen.add(text)
        if out.tried >= limit:
            out.notes.append(f"only the first {limit} changes were tried; use -m to try more")
            break
        if time.time() > end:
            out.notes.append(f"stopped after {BUDGET} seconds and {out.tried} changes")
            break
        out.tried += 1
        if not still_verifies(f, changed, timeout, hard):
            continue
        if runner is None:
            from .testing import Comparison  # hypothesis is slow to import

            runner = Comparison(f)
        found = runner.difference(changed)
        if found is None:  # it could not be run
            unsure += 1
        elif found:
            values, before, now = found
            out.changes.append(Change(what, node.lineno, values, before, now))
            if len(out.changes) == SHOWN:
                break
    if out.changes:
        out.verdict, out.msg = "weak", "the contract does not say which of these results is right"
    if unsure:
        out.verdict = "unclear" if out.verdict == "no gap" else out.verdict
        out.notes.append(f"{unsure} changed version(s) keep the contract, but could not be compared with the original by running them ({runner.why}); the contract may be too weak")


def only_one_outcome(f, timeout):
    """Prove that the contract fixes the result and the new values of the modified arguments."""
    v = Verifier(f)
    try:
        v.compare_outcomes()
    except Unsupported:
        return False
    s = make_solver(v.w.axioms, int(timeout * 1000))
    for o in v.obs:
        s.push()
        s.add(*o.facts, z3.Not(o.goal))
        bad = s.check() != z3.unsat
        s.pop()
        if bad:
            return False
    return True


def proved(f, timeout, hard):
    """Like verify_function, but stops at the first failure. Most changed versions fail."""
    v, ms = Verifier(f), int(timeout * 1000)
    try:
        v.run()
    except (Unsupported, ValueError):
        return False
    s, second = make_solver(v.w.axioms, ms), None
    # what the change is most likely to break comes first
    for o in sorted(v.obs, key=lambda o: "postcondition" not in o.msg):
        if check_one(o, s, v, ms, None, explain=False):
            if o.nonlinear or not hard:
                return False
            second = second or make_solver(v.w.axioms, ms, nonlinear=True)
            if check_one(o, second, v, ms, None, explain=False):
                return False
    return True


def still_verifies(f, changed, timeout, hard):
    """Replace f by the changed function in its file, and verify that."""
    lines = f.module.source.splitlines(keepends=True)
    first = min([f.node.lineno, *(d.lineno for d in f.node.decorator_list)])
    pad = " " * f.node.col_offset
    new = "".join(pad + x if x.strip() else x for x in (ast.unparse(changed) + "\n").splitlines(keepends=True))
    source = "".join(lines[: first - 1]) + new + "".join(lines[f.node.end_lineno :])
    m = Module(f.module.path, f.module.name, source=source)
    g = next((g for g in m.functions if g.name == f.name), None)
    # new errors: the change made something unacceptable
    return g is not None and not g.broken and not m.errors and proved(g, timeout, hard)


def ghost_kind(f):
    def kind(name):
        x = f.module.scope.get(name)
        if isinstance(x, FuncInfo) and x.mode == "proof":
            return "proof"
        return x.name if isinstance(x, Builtin) and not x.name.startswith("py:") else None

    return kind


def erased(f, node):
    return Eraser(ghost_kind(f)).function(copy.deepcopy(node))


def plain(f, node):
    return ast.unparse(erased(f, node))


# ---------------------------------------------------------------- changing the code

SWAP = {
    ast.Lt: ast.LtE, ast.LtE: ast.Lt, ast.Gt: ast.GtE, ast.GtE: ast.Gt, ast.Eq: ast.NotEq, ast.NotEq: ast.Eq,
    ast.In: ast.NotIn, ast.NotIn: ast.In, ast.Is: ast.IsNot, ast.IsNot: ast.Is,
    ast.Add: ast.Sub, ast.Sub: ast.Add, ast.Mult: ast.Add, ast.FloorDiv: ast.Mult, ast.Mod: ast.FloorDiv,
    ast.And: ast.Or, ast.Or: ast.And,
}  # fmt: skip


def simple(ty):
    """Code for the most boring values of a type."""
    if ty == INT:
        return ["0"]
    if ty == BOOL:
        return ["False", "True"]
    if ty == STR:
        return ["''"]
    if ty == NONE:
        return ["None"]
    if isinstance(ty, ListT):
        return ["[]"]
    if isinstance(ty, SetT):
        return ["set()"]
    if isinstance(ty, (DequeT, CounterT)):
        return ["deque()" if isinstance(ty, DequeT) else "Counter()"]
    if isinstance(ty, DictT):
        return ["{}"]
    if isinstance(ty, TupleT):
        parts = [simple(t) for t in ty.elems]
        return ["(" + "".join(p[0] + ", " for p in parts) + ")"] if parts and all(parts) else []
    if isinstance(ty, UnionT):
        return ["None"] if NONE in ty.members else [c for t in ty.members for c in simple(t)][:1]
    return []


def near(ty, e):
    """Code for values close to the value of e."""
    if ty == INT:
        return [f"({e}) + 1", f"({e}) - 1"]
    if ty == BOOL:
        return [f"not ({e})"]
    if ty == STR:
        return [f"({e}) + 'x'"]
    if isinstance(ty, ListT):
        return [f"({e})[1:]"] + [f"({e}) + [{x}]" for x in simple(ty.elem)[:1]]
    return []


def parse(text):
    return ast.parse(text, mode="eval").body


def changes(f):
    """Yields (description, place, changed function). The most telling changes come first."""
    n = len(f.node.body) - len(f.body)  # docstring and contract

    def with_body(stmts):
        g = copy.copy(f.node)
        g.body = [*f.node.body[:n], *stmts]
        return g

    def edit(i, how):
        """A copy in which `how` was applied to node number i of the body."""
        body = copy.deepcopy(f.body)
        how(nodes(body)[i])
        return with_body(body)

    nodes = lambda body: [x for s in body for x in ast.walk(s)]
    src = lambda x: short(code(f.module, x))
    first = f.body[0] if f.body else f.node

    # 1. forget the whole body
    if f.ret == NONE:
        yield "the function does nothing", first, with_body([ast.Pass()])
    same = [p + ("[:]" if isinstance(t, ListT) else ".copy()" if isinstance(t, (SetT, DictT)) else "") for p, t in f.params if t == f.ret]
    for e in [*simple(f.ret), *same] if f.ret != NONE else []:
        yield f"the whole body is `return {e}`", first, with_body([ast.Return(parse(e))])

    # 2. return something else
    here = nodes(f.body)
    for i, x in enumerate(here):
        if isinstance(x, ast.Return) and x.value is not None:
            old = ast.unparse(x.value)
            for e in [*near(f.ret, old), *simple(f.ret), *same]:
                yield f"`{src(x)}` becomes `return {short(e)}`", x, edit(i, lambda y: setattr(y, "value", parse(e)))

    # 3. also change a field that the contract may have forgotten
    cut = len(f.body) - 1 if f.body and isinstance(f.body[-1], ast.Return) else len(f.body)
    for p, t in f.params:
        c = f.module.classes.get(t.name) if isinstance(t, ClassT) and p in f.modifies else None
        for field, ty in c.fields if c and not c.frozen else []:
            for e in [*near(ty, f"{p}.{field}"), *simple(ty)][:3]:
                extra = f"{p}.{field} = {e}"
                yield f"`{extra}` is added at the end", f.body[-1], with_body([*f.body[:cut], *ast.parse(extra).body, *f.body[cut:]])

    # 4. drop a statement
    def lists(root):
        return [(x, name) for x in ast.walk(root) for name in ("body", "orelse", "finalbody") if isinstance(getattr(x, name, None), list) and getattr(x, name)]

    whole = ast.Module(f.body, [])
    for a, (x, name) in enumerate(lists(whole)):
        for b, s in enumerate(getattr(x, name)):
            if isinstance(s, (ast.Expr, ast.AugAssign, ast.If, ast.For, ast.While, ast.Assign, ast.Raise, ast.Delete, ast.Return, ast.Break, ast.Continue)):
                new = copy.deepcopy(whole)
                y, _ = lists(new)[a]
                getattr(y, name)[b] = ast.Pass()
                yield f"`{src(s)}` is removed", s, with_body(new.body)

    # 5. small slips
    for i, x in enumerate(here):
        if isinstance(x, ast.Compare):
            for k, op in enumerate(x.ops):
                if type(op) in SWAP:
                    new = edit(i, lambda y: y.ops.__setitem__(k, SWAP[type(op)]()))
                    yield f"`{src(x)}` becomes `{short(ast.unparse(at(new, n, i, nodes)))}`", x, new
        elif isinstance(x, (ast.BinOp, ast.BoolOp, ast.AugAssign)) and type(x.op) in SWAP:
            new = edit(i, lambda y: setattr(y, "op", SWAP[type(x.op)]()))
            yield f"`{src(x)}` becomes `{short(ast.unparse(at(new, n, i, nodes)))}`", x, new
        elif isinstance(x, ast.Constant) and type(x.value) is int:
            for v in (x.value + 1, x.value - 1):
                yield f"`{x.value}` becomes `{v}`", x, edit(i, lambda y: setattr(y, "value", v))
        elif isinstance(x, ast.Constant) and type(x.value) is bool:
            yield f"`{x.value}` becomes `{not x.value}`", x, edit(i, lambda y: setattr(y, "value", not y.value))
        elif isinstance(x, (ast.If, ast.IfExp)):
            yield f"the condition `{src(x.test)}` is reversed", x, edit(i, lambda y: setattr(y, "test", ast.UnaryOp(ast.Not(), y.test)))


def at(g, n, i, nodes):
    return nodes(g.body[n:])[i]


def short(text, size=70):
    text = " ".join(text.split())
    return text if len(text) <= size else text[: size - 3] + "..."

