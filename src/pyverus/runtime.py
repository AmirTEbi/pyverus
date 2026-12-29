"""What `from pyverus import *` gives you when a verified file is simply *run*.

Decorators strip all specification code ("ghost" code) from the function, so a verified
program executes as if the annotations were not there.
"""
from __future__ import annotations

import ast
import collections
import collections.abc
import contextlib
import functools
import linecache
import os

GHOST_STATEMENTS = {
    "requires", "ensures", "invariant", "decreases", "modifies", "raises",
    "assume", "reveal_with_fuel", "assert_nonlinear",
}  # fmt: skip
ABSTRACT = {collections.abc.Sequence: list, collections.abc.Iterable: list, collections.abc.Collection: list, collections.abc.Mapping: dict}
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

    def __init__(self, kind, keep_asserts=False):
        self.kind, self.keep_asserts = kind, keep_asserts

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
            return s if self.keep_asserts else None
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
                if not new and field in ("body", "finalbody"):
                    new = [ast.copy_location(ast.Pass(), old[0])]
                setattr(s, field, new)
        for h in getattr(s, "handlers", []):
            h.body = self.body(h.body) or [ast.copy_location(ast.Pass(), h)]
        for case in getattr(s, "cases", []):
            case.body = self.body(case.body) or [ast.copy_location(ast.Pass(), case.pattern)]
        return s

    def function(self, node):
        node.body = self.body(node.body) or [ast.copy_location(ast.Pass(), node)]
        return node


@functools.lru_cache(maxsize=None)
def _parse(filename):
    return ast.parse("".join(linecache.getlines(filename)) or "")


def _find(fn):
    """The definition of fn in its source file."""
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
    return node


def _erase(fn, keep_asserts=False):
    import copy

    node, code = _find(fn), fn.__code__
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

    node = Eraser(kind, keep_asserts).function(copy.deepcopy(node))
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
    return new, kind


def verify(fn=None, *, partial=False):
    """Marks an executable function whose contract must be proved.

    `partial=True` skips the termination proof (the function may run forever)."""
    if fn is None:
        return lambda f: verify(f, partial=partial)
    return _executable(fn, check_result=False)


def trusted(fn):
    """Marks an executable function whose contract is *believed*, not proved."""
    return _executable(fn, check_result=True)


TESTED: list = []  # every @tested function, in order of definition


def tested(fn):
    """Marks an ordinary function, using any library, whose contract is *tested* on many
    generated inputs by `pyverus test`. This is evidence, not a proof."""
    new, kind = _erase(fn, keep_asserts=True)
    TESTED.append(new)
    if os.environ.get("PYVERUS_CHECK", "0") in ("", "0"):
        return new
    return _with_checks(new, fn, kind, True, "@tested")


# ---------------------------------------------------------------- optional run-time checks


class ContractError(AssertionError):
    """Raised only when PYVERUS_CHECK=1: unproved code broke a contract."""


def _executable(fn, check_result):
    new, kind = _erase(fn)
    if os.environ.get("PYVERUS_CHECK", "0") in ("", "0"):
        return new
    return _with_checks(new, fn, kind, check_result)


def _clauses(e):
    return [c for v in e.values for c in _clauses(v)] if isinstance(e, ast.BoolOp) and isinstance(e.op, ast.And) else [e]


def _fits(v, t):
    """Does the value have the annotated type? Unknown kinds of annotation are accepted."""
    import dataclasses
    import types
    import typing

    origin, args = typing.get_origin(t), typing.get_args(t)
    if t is None or t is type(None):
        return v is None
    if t is int:
        return type(v) in (int, bool)
    if t in (bool, str):
        return type(v) is t
    if origin in (typing.Union, types.UnionType):
        return any(_fits(v, a) for a in args)
    if origin in ABSTRACT:  # verified as a list or dict, so that is what it has to be
        t = ABSTRACT[origin][args] if args else ABSTRACT[origin]
        origin, args = typing.get_origin(t), typing.get_args(t)
    if origin is collections.deque:
        return type(v) is collections.deque and v.maxlen is None and all(_fits(x, args[0]) for x in v)
    if origin is collections.Counter:
        return type(v) is collections.Counter and all(_fits(k, args[0]) and type(n) is int for k, n in v.items())
    if origin in (list, set):
        return type(v) is origin and all(_fits(x, args[0]) for x in v)
    if origin is dict:
        return type(v) is dict and all(_fits(k, args[0]) and _fits(x, args[1]) for k, x in v.items())
    if origin is tuple:
        return type(v) is tuple and len(v) == len(args) and all(map(_fits, v, args))
    if isinstance(t, type) and dataclasses.is_dataclass(t):
        return type(v) is t
    return True


def _with_checks(new, fn, kind, check_result, label="@trusted"):
    """Check argument types and `requires` on entry and, for @trusted functions, the promised
    result. Clauses that only the verifier understands (forall, old, @spec...) are skipped."""
    import inspect
    import typing

    node = _find(fn)
    g, sig = fn.__globals__, inspect.signature(fn)
    params = ", ".join(sig.parameters)
    ghost = lambda e: any(isinstance(n, ast.Name) and kind(n.id) for n in ast.walk(e)) or any(
        isinstance(n, ast.Attribute) and any(getattr(getattr(c, n.attr, None), "__pyverus_ghost__", None) for c in g.values() if isinstance(c, type)) for n in ast.walk(e))
    found = {"requires": [], "ensures": []}
    for s in node.body:
        if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call) and isinstance(s.value.func, ast.Name) and kind(s.value.func.id) in found:
            for a in s.value.args:
                lam = isinstance(a, ast.Lambda)
                for c in _clauses(a.body if lam else a):
                    if not ghost(c):
                        text = ast.unparse(c)
                        res = a.args.args[0].arg if lam else "_result"
                        head = params if kind(s.value.func.id) == "requires" else f"{res}{', ' if params else ''}{params}"
                        # a result named like a parameter hides it, exactly as in the contract
                        if res not in sig.parameters:
                            found[kind(s.value.func.id)].append((text, eval(f"lambda {head}: ({text})", g)))
    name = fn.__qualname__
    hints: dict = {}

    @functools.wraps(new)
    def checked(*a, **k):
        if not hints:
            try:
                hints.update(typing.get_type_hints(fn))
            except Exception:  # annotations that cannot be evaluated at run time
                hints[""] = None
        b = sig.bind(*a, **k)
        b.apply_defaults()
        for p, v in b.arguments.items():
            if p in hints and not _fits(v, hints[p]):
                raise ContractError(f"{name}: argument {p}={v!r} is not a {fn.__annotations__[p]}")
        vals = list(b.arguments.values())
        for text, test in found["requires"]:
            if not test(*vals):
                raise ContractError(f"{name}: the caller broke `requires({text})`")
        r = new(*a, **k)
        if check_result:
            if label == "@trusted" and "return" in hints and not _fits(r, hints["return"]):
                raise ContractError(f"{name}: @trusted function returned {r!r}, which is not a {fn.__annotations__['return']}")
            for text, test in found["ensures"]:
                if not test(r, *vals):
                    raise ContractError(f"{name}: {label} function broke its promise `ensures({text})`")
        return r

    return checked


_specs_run: list = []  # non-empty while `pyverus test` evaluates a contract


@contextlib.contextmanager
def running_specs():
    _specs_run.append(True)
    try:
        yield
    finally:
        _specs_run.pop()


def _ghost_function(fn, mode):
    body: list = []

    @functools.wraps(fn)
    def stub(*a, **k):
        if mode in ("spec", "rule") and _specs_run:
            if not body:
                body.append(_erase(fn)[0])
            return body[0](*a, **k)
        raise RuntimeError(f"{fn.__qualname__} is a @{mode} function: it exists only for the verifier and cannot be called")

    stub.__pyverus_ghost__ = mode
    return stub


def spec(fn):
    """Marks a mathematical function, usable only in specifications."""
    return _ghost_function(fn, "spec")


def rule(fn):
    """Marks a condition that holds for every object of a class whenever a function starts or ends."""
    return _ghost_function(fn, "rule")


def proof(fn):
    """Marks a lemma: its body is a proof, checked and then erased."""
    return _ghost_function(fn, "proof")
