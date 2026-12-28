"""What `from pyverus import *` gives you when a verified file is simply *run*.

Decorators strip all specification code ("ghost" code) from the function, so a verified
program executes as if the annotations were not there.
"""
from __future__ import annotations

import ast
import functools
import linecache

GHOST_STATEMENTS = {
    "requires", "ensures", "invariant", "decreases", "modifies", "raises",
    "assume", "reveal_with_fuel", "assert_nonlinear",
}  # fmt: skip
GHOST_BLOCKS = {"prove", "ghost_block"}
GHOST_VALUES = {"ghost", "choose"}
GHOST_EXPRS = {"forall", "exists", "implies", "iff", "old", "permutation"}


def _stub(name):
    def f(*_a, **_k):
        raise RuntimeError(
            f"pyverus.{name} is specification-only and cannot be executed; "
            f"use it inside a function decorated with @verify, @spec or @proof"
        )

    f.__name__ = f.__qualname__ = name
    f.__pyverus_ghost__ = name
    return f


STUBS = {n: _stub(n) for n in sorted(GHOST_STATEMENTS | GHOST_BLOCKS | GHOST_VALUES | GHOST_EXPRS)}


class Eraser(ast.NodeTransformer):
    """Removes ghost code. `kind(name)` says what a global name is:
    a ghost construct's name, "proof" for proof functions, or None."""

    def __init__(self, kind):
        self.kind = kind

    def _call_kind(self, node):
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            return self.kind(node.func.id)
        return None

    def body(self, stmts):
        out = []
        for s in stmts:
            s = self.stmt(s)
            if s is not None:
                out.append(s)
        return out

    def stmt(self, s):
        if isinstance(s, ast.Assert):
            return None
        if isinstance(s, ast.Expr) and self._call_kind(s.value) in GHOST_STATEMENTS | GHOST_VALUES | {"proof"}:
            return None
        if isinstance(s, (ast.Assign, ast.AnnAssign)) and self._call_kind(s.value) in GHOST_VALUES | {"proof"}:
            return None
        if isinstance(s, ast.With) and self._call_kind(s.items[0].context_expr) in GHOST_BLOCKS:
            return None
        for field in ("body", "orelse", "finalbody"):
            old = getattr(s, field, None)
            if isinstance(old, list) and old:
                new = self.body(old)
                if not new and field == "body":
                    new = [ast.copy_location(ast.Pass(), old[0])]
                setattr(s, field, new)
        for case in getattr(s, "cases", []):
            case.body = self.body(case.body) or [ast.copy_location(ast.Pass(), case.pattern)]
        return s

    def function(self, node):
        node.body = self.body(node.body) or [ast.copy_location(ast.Pass(), node)]
        return node


@functools.lru_cache(maxsize=None)
def _parse(filename):
    return ast.parse("".join(linecache.getlines(filename)) or "")


def _erase(fn):
    import copy

    code = fn.__code__
    node = next(
        (
            n
            for n in ast.walk(_parse(code.co_filename))
            if isinstance(n, ast.FunctionDef)
            and n.name == fn.__name__
            and code.co_firstlineno in (n.lineno, *(d.lineno for d in n.decorator_list))
        ),
        None,
    )
    if node is None:
        raise RuntimeError(f"pyverus: cannot find the source of {fn.__qualname__}, so its ghost code cannot be erased")
    tree = _parse(code.co_filename)
    proofs = {
        n.name
        for n in tree.body
        if isinstance(n, ast.FunctionDef) and any(isinstance(d, ast.Name) and d.id == "proof" for d in n.decorator_list)
    }
    g = fn.__globals__

    def kind(name):
        if name in proofs:
            return "proof"
        return getattr(g.get(name), "__pyverus_ghost__", None)

    node = Eraser(kind).function(copy.deepcopy(node))
    node.decorator_list = []
    node.returns = None
    for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
        a.annotation = None
    node.args.defaults, node.args.kw_defaults = [], [None] * len(node.args.kwonlyargs)
    ns: dict = {}
    exec(compile(ast.Module([node], []), code.co_filename, "exec", dont_inherit=True), g, ns)
    new = ns[fn.__name__]
    functools.update_wrapper(new, fn)
    del new.__wrapped__
    new.__defaults__, new.__kwdefaults__ = fn.__defaults__, fn.__kwdefaults__
    return new


def verify(fn=None, *, partial=False):
    """Marks an executable function whose contract must be proved.

    `partial=True` skips the termination proof (the function may run forever)."""
    if fn is None:
        return lambda f: verify(f, partial=partial)
    return _erase(fn)


def trusted(fn):
    """Marks an executable function whose contract is *believed*, not proved."""
    return _erase(fn)


def _ghost_function(fn, mode):
    @functools.wraps(fn)
    def stub(*_a, **_k):
        raise RuntimeError(f"{fn.__qualname__} is a @{mode} function: it exists only for the verifier and cannot be called")

    stub.__pyverus_ghost__ = mode
    return stub


def spec(fn):
    """Marks a mathematical function, usable only in specifications."""
    return _ghost_function(fn, "spec")


def proof(fn):
    """Marks a lemma: its body is a proof, checked and then erased."""
    return _ghost_function(fn, "proof")
