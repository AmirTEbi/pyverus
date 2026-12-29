"""`pyverus test`: look for inputs that break the contract of a @tested function.

Unlike `pyverus check`, this *runs* the code. It can find mistakes but cannot prove that there
are none. In return it works for any Python, including NumPy and pandas."""
from __future__ import annotations

import ast
import collections
import contextlib
import copy
import dataclasses
import datetime
import enum
import functools
import importlib.util
import inspect
import io
import numbers
import signal
import sys
import time
import types
import typing
from pathlib import Path

from hypothesis import HealthCheck, Phase, assume, errors, given, settings
from hypothesis import strategies as st

from . import runtime
from . import typesys as T
from .inputs import Array, Between, Columns

CONTRACT = {"requires", "ensures", "raises", "modifies"}


class SetupError(Exception):
    """The contract or the annotations cannot be used for testing."""

    def __init__(self, msg, node=None):
        super().__init__(msg)
        self.msg, self.node = msg, node


class Broken(Exception):
    """An input was found that breaks the contract."""

    def __init__(self, msg, node):
        super().__init__(msg)
        self.msg, self.node = msg, node


class TooSlow(BaseException):
    pass


class Stuck(KeyboardInterrupt):
    """The function did not return. Hypothesis passes this on at once: looking for a simpler input
    would mean waiting again and again."""


@dataclasses.dataclass
class Outcome:
    name: str
    path: str
    line: int
    ok: bool = False
    inputs: int = 0
    seconds: float = 0.0
    msg: str = ""
    col: int = 0
    end_col: int = 0
    source: str = ""
    values: list = dataclasses.field(default_factory=list)  # [(parameter, text)]
    notes: list = dataclasses.field(default_factory=list)


# ---------------------------------------------------------------- the contract as Python code


class Runnable(ast.NodeTransformer):
    """Turns contract expressions into code: old(e) looks at copies made before the call."""

    def __init__(self, kind, params):
        self.kind, self.params, self.in_old = kind, params, False

    def visit_Name(self, n):
        return ast.copy_location(ast.Name("_old_" + n.id, n.ctx), n) if self.in_old and n.id in self.params else n

    def visit_Call(self, n):
        k = self.kind(n.func.id) if isinstance(n.func, ast.Name) else None
        if k in ("forall", "exists"):
            raise SetupError(f"{k}(...) ranges over infinitely many values, so it cannot be run; use {'all' if k == 'forall' else 'any'}(... for i in range(...))", n)
        if k == "old" and len(n.args) == 1:
            before, self.in_old = self.in_old, True
            try:
                return self.visit(n.args[0])
            finally:
                self.in_old = before
        if k in ("implies", "iff") and len(n.args) == 2:
            a, b = map(self.visit, n.args)
            # implies must not evaluate b if a is false
            new = ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), a), b]) if k == "implies" else ast.Compare(ast.UnaryOp(ast.Not(), a), [ast.Eq()], [ast.UnaryOp(ast.Not(), b)])
            return ast.copy_location(new, n)
        if k == "permutation":
            return ast.copy_location(ast.Call(ast.Name("_permutation", ast.Load()), [self.visit(a) for a in n.args], []), n)
        if k in runtime.STUBS:
            raise SetupError(f"{k}(...) cannot be used in this contract", n)
        return self.generic_visit(n)


def permutation(a, b):
    a, b = list(a), list(b)
    for x in a:
        i = next((i for i, y in enumerate(b) if same(x, y)), None)
        if i is None:
            return False
        b.pop(i)
    return not b


class Contract:
    def __init__(self, fn, parts=CONTRACT):
        self.fn, g = fn, fn.__globals__
        self.node = runtime._find(fn)
        self.sig = inspect.signature(fn)
        kind = lambda name: getattr(g.get(name), "__pyverus_ghost__", None)
        self.requires, self.ensures, self.raises, self.modifies = [], [], [], []
        top = [s.value for s in self.node.body if isinstance(s, ast.Expr) and isinstance(s.value, ast.Call)]
        for n in ast.walk(self.node):
            if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and kind(n.func.id) in CONTRACT and not any(n is t for t in top):
                raise SetupError(f"{n.func.id}(...) must be a statement at the top of the function", n)
        params = list(self.sig.parameters)

        def code(e, *first):
            body = Runnable(kind, params).visit(copy.deepcopy(e))
            args = [*first, *params, *("_old_" + p for p in params)]
            lam = ast.Lambda(ast.arguments([], [ast.arg(a) for a in args], None, [], [], None, []), body)
            tree = ast.fix_missing_locations(ast.copy_location(ast.Expression(lam), e))
            return eval(compile(tree, fn.__code__.co_filename, "eval"), {**g, "_permutation": permutation})

        for c in top:
            k = kind(c.func.id) if isinstance(c.func, ast.Name) else None
            if k not in parts:
                continue
            if c.keywords:
                raise SetupError(f"{k} takes no keyword arguments", c)
            if k == "modifies":
                for a in c.args:
                    if not isinstance(a, ast.Name) or a.id not in params:
                        raise SetupError("modifies(...) takes parameter names", a)
                    self.modifies.append(a.id)
            elif k == "raises":
                if len(c.args) != 2:
                    raise SetupError("write raises(ExceptionName, condition)", c)
                exc = eval(compile(ast.Expression(c.args[0]), "<raises>", "eval"), g)
                self.raises.append((exc, code(c.args[1]), c))
            else:
                for a in c.args:
                    lam = isinstance(a, ast.Lambda)
                    if lam and (k == "requires" or len(a.args.args) != 1):
                        raise SetupError("only ensures takes a lambda, with one parameter: the result", a)
                    res = a.args.args[0].arg if lam else "_result"
                    if res in params:
                        raise SetupError(f"the result cannot be called `{res}`, because a parameter has that name", a)
                    for e in runtime._clauses(a.body if lam else a):
                        getattr(self, k).append((code(e, res), e))


# ---------------------------------------------------------------- comparing values


def _mod(name):
    """NumPy or pandas, if the program uses it."""
    return sys.modules.get(name)


def same(a, b):
    """Equality that also works for arrays and tables, and where NaN equals NaN."""
    np, pd = _mod("numpy"), _mod("pandas")
    if a is b:
        return True
    if type(a) is not type(b):
        return False
    if pd and isinstance(a, (pd.DataFrame, pd.Series, pd.Index)):
        return a.equals(b) and getattr(a, "name", None) == getattr(b, "name", None)
    if np and isinstance(a, np.ndarray):
        if a.shape != b.shape or a.dtype != b.dtype:
            return False
        return all(same(x, y) for x, y in zip(a.ravel().tolist(), b.ravel().tolist()))
    if isinstance(a, (list, tuple)):
        return len(a) == len(b) and all(map(same, a, b))
    if isinstance(a, dict) and not isinstance(a, collections.Counter):
        return list(a) == list(b) and all(same(a[k], b[k]) for k in a)
    if dataclasses.is_dataclass(a):
        return all(same(getattr(a, f.name), getattr(b, f.name)) for f in dataclasses.fields(a))
    if a != a and b != b:
        return True
    if plain_object(a):
        return vars(a).keys() == vars(b).keys() and all(same(v, vars(b)[k]) for k, v in vars(a).items())
    if isinstance(a, collections.deque):
        return a.maxlen == b.maxlen and same(list(a), list(b))
    return bool(a == b)


def plain_object(a):
    """An object that == compares by identity, so its fields have to be compared instead."""
    return hasattr(a, "__dict__") and type(a).__eq__ is object.__eq__ and not isinstance(a, (type, types.FunctionType, types.ModuleType))


def show(v):
    np, pd = _mod("numpy"), _mod("pandas")
    if pd and isinstance(v, pd.DataFrame):
        plain = list(v.index) == list(range(len(v)))
        return f"DataFrame({v.to_dict('list')}{'' if plain else f', index={list(v.index)}'})"
    if pd and isinstance(v, pd.Series):
        return f"Series({v.tolist()}, index={list(v.index)}, name={v.name!r})"
    if np and isinstance(v, np.ndarray):
        return f"array({v.tolist()}, dtype={v.dtype})" + (f"  # shape {v.shape}" if v.size == 0 else "")
    if plain_object(v) and type(v).__repr__ is object.__repr__:
        return f"{type(v).__name__}({', '.join(f'{k}={show(x)}' for k, x in vars(v).items())})"
    if type(v) is list:
        return f"[{', '.join(map(show, v))}]"
    return repr(v)


# ---------------------------------------------------------------- generating inputs

SIZE = 5  # largest size of a dimension, and of a list
WORDS = ["", "a", "b", "A", " a"]


def _annotated(t):
    """Annotated[T, note, ...] -> (T, the note meant for pyverus or None)"""
    if typing.get_origin(t) is typing.Annotated:
        base, *notes = typing.get_args(t)
        return base, next((n for n in notes if isinstance(n, (Between, Array, Columns, st.SearchStrategy))), None)
    return t, None


def ints(low=None, high=None):
    # Small numbers often, so that equal values and boundary cases occur.
    wide = st.integers(-1000 if low is None else low, 1000 if high is None else high) if (low is None or high is None or low <= high) else st.nothing()
    lo, hi = max(-3, -3 if low is None else low), min(3, 3 if high is None else high)
    return st.one_of(st.integers(lo, hi), wide) if lo <= hi else wide


def floats(low=None, high=None, nan=False):
    lo, hi = -1e6 if low is None else low, 1e6 if high is None else high
    small = [float(x) for x in (0, 1, -1, 2, 0.5) if lo <= x <= hi]
    parts = [st.floats(lo, hi, allow_nan=False, allow_infinity=False, allow_subnormal=False)]
    if small:
        parts.insert(0, st.sampled_from(small))
    if nan:
        parts.append(st.just(float("nan")))
    return st.one_of(parts)


def scalars(dtype, low, high, nan):
    np = _mod("numpy")
    kind = np.dtype(dtype).kind
    if kind in "iu":
        info = np.iinfo(dtype)
        lo, hi = max(-1000 if low is None else int(low), int(info.min)), min(1000 if high is None else int(high), int(info.max))
        return ints(lo, hi)
    if kind == "f":
        return floats(low, high, nan)
    if kind == "b":
        return st.booleans()
    if kind in "UOT":
        return strategy(str)
    raise SetupError(f"arrays of {np.dtype(dtype)} cannot be generated")


@st.composite
def arrays(draw, a, dims):
    np = _mod("numpy")
    shape = tuple(size(draw, d, dims) for d in a.dims)
    n = 1
    for k in shape:
        n *= k
    xs = draw(st.lists(scalars(a.dtype, a.low, a.high, a.nan), min_size=n, max_size=n))
    return np.array(xs, dtype=a.dtype).reshape(shape)


def size(draw, d, dims):
    if isinstance(d, int):
        return d
    if d not in dims:
        dims[d] = draw(st.integers(0, SIZE))
    return dims[d]


@st.composite
def tables(draw, c):
    pd = _mod("pandas")
    n = draw(st.integers(0, SIZE + 1))
    index = range(n)
    if n and draw(st.integers(0, 3)) == 0:
        index = draw(st.lists(st.integers(0, 20), min_size=n, max_size=n, unique=True))
    data = {}
    for name, t in c.types.items():
        base, _ = _annotated(t)
        s = strategy(t)
        if c.missing and base in (float, str):
            s = st.one_of(s, s, st.just(float("nan") if base is float else None))
        xs = draw(st.lists(s, min_size=n, max_size=n))
        dtype = {int: "int64", float: "float64", bool: "bool", datetime.datetime: "datetime64[ns]"}.get(base)
        data[name] = pd.Series(xs, dtype=dtype) if dtype or n else pd.Series(["x"]).iloc[:0]
        data[name].index = pd.Index(index)
    return pd.DataFrame(data, index=pd.Index(index))


def strategy(t, dims=None, where="this value"):
    base, note = _annotated(t)
    dims = {} if dims is None else dims
    np, pd = _mod("numpy"), _mod("pandas")
    rec = lambda x: strategy(x, dims, where)
    if isinstance(note, st.SearchStrategy):
        return note
    if isinstance(note, Between):
        return ints(note.low, note.high) if base is int else floats(note.low, note.high, note.nan)
    if isinstance(note, Array):
        return arrays(note, dims)
    if isinstance(note, Columns):
        return tables(note)
    if base is None or base is type(None):
        return st.none()
    if base is int:
        return ints()
    if base is float:
        return floats()
    if base is bool:
        return st.booleans()
    if base is str:
        return st.one_of(st.sampled_from(WORDS), st.text(max_size=8))
    if base is datetime.datetime:
        return st.datetimes(datetime.datetime(1990, 1, 1), datetime.datetime(2050, 1, 1)).map(lambda d: d.replace(microsecond=0))
    if np and (base is np.ndarray or typing.get_origin(base) is np.ndarray):
        raise SetupError(f'{where} is an array, but its shape is not known; write for example Annotated[np.ndarray, array("n", "m")]')
    if pd and base is pd.DataFrame:
        raise SetupError(f'{where} is a DataFrame, but its columns are not known; write for example Annotated[pd.DataFrame, columns({{"age": int}})]')
    if pd and base is pd.Series:
        return tables(Columns({"x": float}, False)).map(lambda d: d["x"].rename(None))
    if np and isinstance(base, type) and issubclass(base, np.generic):
        return scalars(base, None, None, False).map(base)
    origin, args = typing.get_origin(base), typing.get_args(base)
    if origin in (typing.Union, types.UnionType):
        return st.one_of([rec(a) for a in args])
    if origin is typing.Literal:
        return st.sampled_from(args)
    if origin in runtime.ABSTRACT and args:
        return rec(runtime.ABSTRACT[origin][args])
    if origin is collections.deque and args:
        return st.lists(rec(args[0]), max_size=SIZE + 1).map(collections.deque)
    if origin is collections.Counter and args:
        return st.lists(rec(args[0]), max_size=SIZE + 1).map(collections.Counter)
    if origin in (list, set, frozenset) and args:
        return {list: st.lists, set: st.sets, frozenset: st.frozensets}[origin](rec(args[0]), max_size=SIZE + 1)
    if origin is dict and args:
        return st.dictionaries(rec(args[0]), rec(args[1]), max_size=SIZE)
    if origin is tuple and args:
        return st.lists(rec(args[0]), max_size=SIZE).map(tuple) if args[-1] is Ellipsis else st.tuples(*map(rec, args))
    if isinstance(base, type) and issubclass(base, enum.Enum):
        return st.sampled_from(base)
    if isinstance(base, type) and dataclasses.is_dataclass(base):
        hints = typing.get_type_hints(base, include_extras=True)
        return st.deferred(lambda: st.builds(base, **{f.name: rec(hints[f.name]) for f in dataclasses.fields(base) if f.init}))
    raise SetupError(f"pyverus does not know how to generate {where} of type {getattr(base, '__name__', base)}; write Annotated[..., s] with a Hypothesis strategy s")


def misfit(v, t, dims):
    """Why the result v does not have the annotated type t, or None. NumPy numbers count as numbers."""
    base, note = _annotated(t)
    np, pd = _mod("numpy"), _mod("pandas")
    bad = f"the result {show(v)[:200]} is not a {getattr(base, '__name__', base)}"
    if isinstance(note, Array):
        if not isinstance(v, np.ndarray):
            return bad
        want = tuple(d if isinstance(d, int) else dims.get(d, d) for d in note.dims)
        fits = len(want) == v.ndim
        for d, k in zip(note.dims, v.shape):
            fits = fits and (d == k if isinstance(d, int) else dims.setdefault(d, k) == k)
        if not fits:
            return f"the result has shape {v.shape}, but the annotation promises ({', '.join(map(str, note.dims))}) = ({', '.join(map(str, want))})"
        if v.dtype.kind != np.dtype(note.dtype).kind:
            return f"the result contains {v.dtype}, but the annotation promises {np.dtype(note.dtype)}"
        return None
    if isinstance(note, Columns):
        if not isinstance(v, pd.DataFrame):
            return bad
        for name, ct in note.types.items():
            if name not in v.columns:
                return f"the result has no column {name!r}, only {list(v.columns)}"
            kinds = {int: "iu", float: "f", bool: "b", datetime.datetime: "M"}.get(_annotated(ct)[0])
            if kinds and v[name].dtype.kind not in kinds:
                return f"column {name!r} of the result contains {v[name].dtype}, not {_annotated(ct)[0].__name__}"
        return None
    if isinstance(note, Between):
        return misfit(v, base, dims) or (None if note.low <= v <= note.high or note.nan and v != v else f"the result {v!r} is not between {note.low} and {note.high}")
    origin, args = typing.get_origin(base), typing.get_args(base)
    boolish = isinstance(v, bool) or np and isinstance(v, np.bool_)
    if base is None or base is type(None):
        ok = v is None
    elif base is int:
        ok = isinstance(v, numbers.Integral) or boolish
    elif base is float:
        ok = isinstance(v, numbers.Real) or boolish
    elif base is bool:
        ok = boolish
    elif origin in (typing.Union, types.UnionType):
        ok = any(misfit(v, a, dims) is None for a in args)
    elif origin is typing.Literal:
        ok = v in args
    elif origin in (list, set, frozenset) and args:
        ok = isinstance(v, origin) and all(misfit(x, args[0], dims) is None for x in v)
    elif origin is dict and args:
        ok = isinstance(v, dict) and all(misfit(k, args[0], dims) is None and misfit(x, args[1], dims) is None for k, x in v.items())
    elif origin is tuple and args and args[-1] is not Ellipsis:
        ok = isinstance(v, tuple) and len(v) == len(args) and all(misfit(x, a, dims) is None for x, a in zip(v, args))
    else:
        cls = origin or base
        ok = not isinstance(cls, type) or getattr(cls, "_is_protocol", False) or isinstance(v, cls)
    return None if ok else bad


# ---------------------------------------------------------------- running


@contextlib.contextmanager
def time_limit(seconds):
    if not seconds or not hasattr(signal, "setitimer"):
        yield
        return

    def stop(*_):
        raise TooSlow

    old = signal.signal(signal.SIGALRM, stop)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        yield
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, old)


def holds(test, node, what, *args):
    """Evaluate one clause of the contract."""
    try:
        with runtime.running_specs(), time_limit(20):
            return bool(test(*args))
    except TooSlow:
        raise Broken(f"evaluating this {what} clause takes too long", node) from None
    except Exception as e:
        hint = "; use .all() or .any()" if "ambiguous" in str(e) else ""
        raise Broken(f"this {what} clause cannot be evaluated: {type(e).__name__}: {e}{hint}", node) from None


def run_tests(fn, n=200, limit=10.0) -> Outcome:
    code = fn.__code__
    out = Outcome(fn.__qualname__, code.co_filename, code.co_firstlineno)
    start = time.time()
    where = None
    try:
        where = _search(fn, n, limit, out)
    except SetupError as e:
        out.msg, where = f"cannot be tested: {e.msg}", e.node
    node = where or runtime._find(fn)
    out.line, out.col = node.lineno, node.col_offset
    lines = Path(code.co_filename).read_text().splitlines()
    out.source = lines[out.line - 1] if out.line <= len(lines) else ""
    whole = node.end_lineno == node.lineno
    out.end_col = node.end_col_offset if whole else max(len(out.source), out.col + 1)
    out.seconds = time.time() - start
    return out


def _search(fn, n, limit, out):
    """Fill in `out`; returns the node to point at if something is wrong."""
    if "<locals>" in fn.__qualname__ or "." in fn.__qualname__:
        raise SetupError("only functions at the top level of a file can be tested, not methods or inner functions")
    c = Contract(fn)
    params = c.sig.parameters
    try:
        hints = typing.get_type_hints(fn, include_extras=True)
    except Exception as e:
        raise SetupError(f"the type annotations cannot be evaluated: {e}") from None
    for p in params.values():
        if p.kind in (p.VAR_POSITIONAL, p.VAR_KEYWORD):
            raise SetupError("*args and **kwargs are not supported")
        if p.name not in hints:
            raise SetupError(f"parameter `{p.name}` needs a type annotation, so that inputs can be generated")
        strategy(hints[p.name], {}, f"`{p.name}`")  # report problems before running anything
    last: dict = {}

    @st.composite
    def inputs(draw):
        dims: dict = {}
        return {p: draw(strategy(hints[p], dims, f"`{p}`")) for p in params}, dims

    def one(drawn):
        args, dims = drawn
        dims = dict(dims)
        before = copy.deepcopy(args)
        cur, old = list(args.values()), list(before.values())
        for test, e in c.requires:
            if not holds(test, e, "requires", None, *cur, *old):
                if not params:
                    raise SetupError("nothing was tested, because `requires` is false", e)
                assume(False)
        out.inputs += 1
        last.clear()
        last.update({p: show(v) for p, v in args.items()})
        pos = [args[p.name] for p in params.values() if p.kind is not p.KEYWORD_ONLY]
        kw = {p.name: args[p.name] for p in params.values() if p.kind is p.KEYWORD_ONLY}
        error = result = None
        try:
            with time_limit(limit), contextlib.redirect_stdout(io.StringIO()):
                result = fn(*pos, **kw)
        except TooSlow:
            raise Stuck from None
        except KeyboardInterrupt:
            raise
        except BaseException as e:
            error = e
        for p in params:
            if p not in c.modifies and not same(args[p], before[p]):
                raise Broken(f"`{p}` was changed, from {before_text(before[p])} to {before_text(args[p])}; work on a copy, or declare modifies({p})", c.node)
        if error is not None:
            declared = [(t, node) for exc, t, node in c.raises if isinstance(error, exc)]
            if any(holds(t, node, "raises", *old, *old) for t, node in declared):
                return
            at = _line_of(error, fn, c.node)
            text = f"{type(error).__name__}: {error}".strip().rstrip(":").splitlines()[0][:300]
            raise Broken(f"raises {text}" + (", outside the condition declared with raises(...)" if declared else ""), at) from None
        if "return" in hints:
            why = misfit(result, hints["return"], dims)
            if why:
                raise Broken(why, c.node.returns)
        for test, e in c.ensures:
            if not holds(test, e, "ensures", result, *cur, *old):
                raise Broken(f"this promise is broken: the result is {show(result)[:300]}", e)

    if not c.ensures:
        out.notes.append("it has no ensures(...), so only crashes, changed arguments and the result type were checked")
    run = searching(n)(given(inputs())(one)) if params else (lambda: one(({}, {})))
    try:
        # Hypothesis prints its own report; ours is shown instead.
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
            run()
    except Broken as e:
        out.msg, out.values = e.msg, list(last.items())
        return e.node
    except Stuck:
        out.msg = f"still running after {limit:g} seconds"
        out.values = list(last.items())
        return c.node
    except errors.Unsatisfiable:
        out.msg = "nothing was tested: none of the generated inputs satisfied `requires`; describe the inputs more precisely, e.g. with between(low, high)"
        return c.node
    except errors.Flaky:
        out.msg = "the same input gives different outcomes; make the function deterministic, for example by passing in the random generator or its seed"
        out.values = list(last.items())
        return c.node
    if not out.inputs:
        out.msg = "nothing was tested: none of the generated inputs satisfied `requires`"
        return c.node
    out.ok = True
    if c.requires and out.inputs < min(n, 20):
        out.notes.append(f"only {out.inputs} of the generated inputs satisfied `requires`; describe the inputs more precisely, e.g. with between(low, high)")
    return None


def searching(n):
    return settings(max_examples=n, database=None, deadline=None, derandomize=True, report_multiple_bugs=False, print_blob=False,
                    suppress_health_check=list(HealthCheck), phases=[Phase.generate, Phase.shrink])


def before_text(v):
    t = show(v)
    return t if len(t) <= 120 else t[:117] + "..."


def _line_of(error, fn, default):
    """The line inside the tested function where the exception came from."""
    tb, line = error.__traceback__, None
    while tb:
        if tb.tb_frame.f_code is fn.__code__:
            line = tb.tb_lineno
        tb = tb.tb_next
    hits = [s for s in ast.walk(default) if isinstance(s, ast.stmt) and s is not default and line and s.lineno <= line <= s.end_lineno]
    return min(hits, key=lambda s: s.end_lineno - s.lineno, default=default)


def load(path):
    """Import a file -> its @tested functions, in order. This runs the file's top-level code."""
    path = Path(path).resolve()
    runtime.TESTED.clear()
    sys.path.insert(0, str(path.parent))
    try:
        spec = importlib.util.spec_from_file_location(path.stem, path)
        m = importlib.util.module_from_spec(spec)
        sys.modules[path.stem] = m
        spec.loader.exec_module(m)
    finally:
        sys.path.remove(str(path.parent))
    return [f for f in runtime.TESTED if Path(f.__code__.co_filename).resolve() == path]


# ---------------------------------------------------------------- comparing two versions (pyverus audit)


class Differs(Exception):
    pass


@functools.lru_cache(maxsize=None)
def _loaded(path):
    with contextlib.redirect_stdout(io.StringIO()):
        load(path)
    return sys.modules[Path(path).stem]


class Comparison:
    """Looks for an input on which a changed version of a verified function behaves differently."""

    def __init__(self, f):
        self.f, self.why = f, ""
        try:
            self.owner = _loaded(str(f.module.path))
            if f.cls:
                self.owner = getattr(self.owner, f.cls.name)
            self.fn = getattr(self.owner, f.node.name)
            self.params = list(inspect.signature(self.fn).parameters)
            if f.cls and not f.static and not self.params or f.static or f.init or f.prop:
                raise SetupError("changed versions of __init__, properties and static methods are not run")
            self.requires = Contract(self.fn, {"requires"}).requires
            self.inputs = st.fixed_dictionaries({p: self.make(t) for p, t in f.params})
        except SetupError as e:
            self.why = e.msg
        except Exception as e:
            self.why = f"{type(e).__name__}: {e}"

    def make(self, ty):
        """A strategy for a type as the verifier sees it. Objects are built without __init__, and
        kept if the @rules of their class hold."""
        if ty in (T.INT, T.BOOL, T.STR, T.NONE):
            return strategy({T.INT: int, T.BOOL: bool, T.STR: str, T.NONE: None}[ty])
        if isinstance(ty, T.VarT):
            return ints()
        if isinstance(ty, T.ListT):
            return st.lists(self.make(ty.elem), max_size=SIZE + 1)
        if isinstance(ty, T.DequeT):
            return st.lists(self.make(ty.elem), max_size=SIZE + 1).map(collections.deque)
        if isinstance(ty, T.CounterT):
            return st.lists(self.make(ty.elem), max_size=SIZE + 1).map(collections.Counter)
        if isinstance(ty, T.SetT):
            return st.sets(self.make(ty.elem), max_size=SIZE + 1)
        if isinstance(ty, T.DictT):
            return st.dictionaries(self.make(ty.key), self.make(ty.val), max_size=SIZE)
        if isinstance(ty, T.TupleT):
            return st.tuples(*map(self.make, ty.elems))
        if isinstance(ty, T.UnionT):
            return st.one_of(*map(self.make, ty.members))
        info = self.f.module.classes[ty.name]
        cls = getattr(_loaded(str(info.module.path)) if info.module is not self.f.module else sys.modules[Path(self.f.module.path).stem], ty.name)

        def build(values):
            x = object.__new__(cls)
            for k, v in values.items():
                object.__setattr__(x, k, v)
            return x

        def fits(x):
            with runtime.running_specs():
                return all(getattr(x, m.node.name)() for m in info.rules)

        return st.deferred(lambda: st.fixed_dictionaries({n: self.make(t) for n, t in info.fields}).map(build).filter(fits))

    def compile(self, node):
        """The changed function, without annotations, next to the original's globals."""
        node = ast.parse(ast.unparse(node)).body[0]
        node.decorator_list, node.returns, node.type_params = [], None, []
        for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs:
            a.annotation = None
        node.args.defaults, node.args.kw_defaults = [], [None] * len(node.args.kwonlyargs)
        g, ns = dict(self.fn.__globals__), {}
        exec(compile(ast.Module([node], []), "<changed>", "exec", dont_inherit=True), g, ns)
        new = ns[node.name]
        new.__defaults__, new.__kwdefaults__ = self.fn.__defaults__, self.fn.__kwdefaults__
        if not self.f.cls:
            g[node.name] = new  # for recursion
        return new

    def outcome(self, fn, args):
        args = copy.deepcopy(args)
        kwonly = {p.name for p in inspect.signature(self.fn).parameters.values() if p.kind is p.KEYWORD_ONLY}
        if self.f.cls:
            setattr(self.owner, self.f.node.name, fn)
        try:
            with time_limit(2), contextlib.redirect_stdout(io.StringIO()):
                r = ("returns", fn(*(v for p, v in args.items() if p not in kwonly), **{p: args[p] for p in kwonly}))
        except (TooSlow, RecursionError, MemoryError):
            assume(False)
        except Exception as e:
            r = ("raises", type(e).__name__)
        finally:
            if self.f.cls:
                setattr(self.owner, self.f.node.name, self.fn)
        return (*r, {p: args[p] for p in self.f.modifies})

    def text(self, out):
        how, what, changed = out
        parts = [f"raises {what}"] if how == "raises" else [] if what is None and changed else [f"returns {show(what)}"]
        return ", ".join([*parts, *(f"{p} ends as {show(v)}" for p, v in changed.items())])

    def difference(self, changed, n=200):
        """(input, outcome before, outcome now), or False if none was found, or None if it cannot run."""
        if self.why:
            return None
        from .audit import erased

        last, ran = [], []

        def one(args):
            args = {p: args[p] for p in self.params}  # Hypothesis may reorder them
            for test, e in self.requires:
                if not holds(test, e, "requires", None, *args.values(), *args.values()):
                    assume(False)
            a, b = self.outcome(self.fn, args), self.outcome(new, args)
            ran.append(1)
            if not same(a, b):
                last[:] = [[(p, show(v)) for p, v in args.items()], self.text(a), self.text(b)]
                raise Differs

        try:
            new = self.compile(erased(self.f, changed))
            with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
                searching(n)(given(self.inputs)(one))() if self.params else one({})
        except Differs:
            return tuple(last)
        except errors.Unsatisfiable:
            pass
        except (Broken, errors.Flaky) as e:
            why = getattr(e, "msg", "") or "the same input gives different outcomes"
            self.why = "its `requires` uses forall or exists, which cannot be run" if "specification-only" in why else why
            return None
        if not ran:
            self.why = "none of the generated inputs satisfied `requires`"
            return None
        return False
