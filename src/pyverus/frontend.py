"""Reads Python source: which functions carry contracts, what the types are, what names mean."""
from __future__ import annotations

import ast
import builtins
from dataclasses import dataclass, field
from dataclasses import replace as dataclass_replace
from pathlib import Path

from . import runtime
from .typesys import *

DSL = set(runtime.STUBS) | {"verify", "spec", "proof", "trusted", "tested", "rule"}
# Modules of the standard library whose contracts come with pyverus, in pyverus/contracts
LIBRARY = {"math", "bisect", "random", "heapq"}
PLAIN_DUNDER = ("__init__", "__len__", "__contains__", "__repr__", "__str__")


ABSTRACT = ("Sequence", "Iterable", "Collection", "Mapping", "Hashable")


class Unsupported(Exception):
    """The program uses something pyverus does not model, or breaks one of its rules."""

    def __init__(self, node, msg):
        super().__init__(msg)
        self.node, self.msg = node, msg
        self.module = None


# What a module-level name can mean
@dataclass
class Builtin:
    name: str  # a pyverus construct, or "py:len" etc.


@dataclass
class Const:
    node: ast.expr
    module: "Module"


@dataclass
class Alias:
    node: ast.expr
    module: "Module"
    busy: bool = False


@dataclass
class Library:
    """`import math`: the module as a whole."""

    module: "Module"


@dataclass
class Opaque:
    why: str


@dataclass(frozen=True)
class Exc:
    """An exception class. `exact` is False if the object may belong to a subclass."""

    name: str
    ancestors: frozenset  # includes the class itself
    exact: bool = True

    def under(self, other):
        return other.name in self.ancestors

    @property
    def short(self):
        return self.name.split(":")[-1]


def builtin_exception(name) -> Exc | None:
    c = getattr(builtins, name, None)
    if isinstance(c, type) and issubclass(c, BaseException):
        return Exc(c.__name__, frozenset(b.__name__ for b in c.__mro__ if b is not object))
    return None


@dataclass
class FuncInfo:
    name: str
    node: ast.FunctionDef
    module: "Module"
    mode: str  # exec | spec | proof
    trusted: bool = False
    tested: bool = False  # like trusted, but `pyverus test` looks for counterexamples
    partial: bool = False
    broken: bool = False  # its signature or contract has an error, which is in Module.errors
    cls: "ClassInfo | None" = None
    prop: bool = False  # @property
    static: bool = False  # @staticmethod
    rule: bool = False  # @rule: a condition that holds for every object of the class
    params: list = field(default_factory=list)  # [(name, Ty)]
    defaults: dict = field(default_factory=dict)
    ret: Ty = NONE
    requires: list = field(default_factory=list)
    ensures: list = field(default_factory=list)
    raises: list = field(default_factory=list)
    modifies: list = field(default_factory=list)
    decreases: list | None = None
    body: list = field(default_factory=list)
    scc: frozenset = frozenset()
    recursive: bool = False

    @property
    def key(self):
        return f"{self.module.name}:{self.name}"

    @property
    def init(self):
        return self.cls is not None and self.node.name == "__init__"


@dataclass
class ClassInfo:
    name: str
    node: ast.ClassDef
    module: "Module"
    frozen: bool
    fields: list = field(default_factory=list)
    defaults: dict = field(default_factory=dict)
    methods: dict = field(default_factory=dict)
    plain: bool = False  # not a dataclass: made by __init__, and == compares identity

    @property
    def rules(self):
        return [m for m in self.methods.values() if isinstance(m, FuncInfo) and m.rule]


def ghost_call(stmt, names, scope):
    """If stmt is `name(...)` for a pyverus construct in `names`, return (construct, call)."""
    if isinstance(stmt, ast.Expr) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name):
        b = scope.get(stmt.value.func.id)
        if isinstance(b, Builtin) and b.name in names:
            return b.name, stmt.value
    return None, None


def split_clauses(node):
    """`a and b` counts as two clauses, so an error can point at the failing half."""
    if isinstance(node, ast.BoolOp) and isinstance(node.op, ast.And):
        return [c for v in node.values for c in split_clauses(v)]
    return [node]


def lambda_clauses(node):
    if isinstance(node, ast.Lambda):
        return [ast.copy_location(ast.Lambda(node.args, c), c) for c in split_clauses(node.body)]
    return split_clauses(node)


def is_docstring(s):
    return isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant) and isinstance(s.value.value, str)


class Module:
    def __init__(self, path, name=None, classes=None, loading=(), cache=None, source=None):
        self.path = Path(path).resolve()
        self.name = name or self.path.stem
        self.source = self.path.read_text() if source is None else source
        self.classes = classes if classes is not None else {}  # shared by all modules of a run
        self.cache = cache if cache is not None else {}
        self.loading = (*loading, self.path)
        self.scope: dict = {}
        self.functions: list[FuncInfo] = []
        self.tested: list[str] = []  # names of @tested functions
        self.errors: list[Unsupported] = []
        self.tree = ast.parse(self.source, str(self.path))
        self._collect()
        self._resolve()
        self._call_graph()

    # -- pass 1: module-level names
    def _bind(self, name, what):
        if name in self.scope:
            what = Opaque(f"`{name}` is defined more than once in this module")
        self.scope[name] = what

    def _opaque_names(self, node, why):
        for n in ast.walk(node):
            if isinstance(n, ast.Name) and isinstance(n.ctx, (ast.Store, ast.Del)):
                self.scope[n.id] = Opaque(why)
            elif isinstance(n, (ast.FunctionDef, ast.ClassDef, ast.AsyncFunctionDef)):
                self.scope[n.name] = Opaque(why)
            elif isinstance(n, (ast.Import, ast.ImportFrom)):
                for a in n.names:
                    self.scope[(a.asname or a.name).split(".")[0]] = Opaque(why)

    def _collect(self):
        later = []
        for s in self.tree.body:
            if isinstance(s, ast.ImportFrom):
                self._import_from(s)
            elif isinstance(s, ast.Import):
                for a in s.names:
                    lib = self._library(a.name)
                    self._bind((a.asname or a.name).split(".")[0], Library(lib) if lib else Opaque("only `from module import name` is understood"))
            elif isinstance(s, (ast.FunctionDef, ast.ClassDef)):
                self._bind(s.name, Opaque("not understood"))
                later.append(s)
            elif isinstance(s, ast.Assign) and len(s.targets) == 1 and isinstance(s.targets[0], ast.Name):
                self._bind(s.targets[0].id, self._module_value(s.value))
            elif isinstance(s, ast.AnnAssign) and isinstance(s.target, ast.Name) and s.value:
                self._bind(s.target.id, self._module_value(s.value))
            elif isinstance(s, ast.TypeAlias):
                self._bind(s.name.id, Alias(s.value, self))
            elif is_docstring(s):
                pass
            else:
                self._opaque_names(s, "it is assigned inside a compound statement at module level")
        for n in ast.walk(self.tree):
            if isinstance(n, ast.Global):
                for g in n.names:
                    self.scope[g] = Opaque("some function declares it `global` and may change it")
        for s in later:
            if self.scope[s.name].__class__ is Opaque and self.scope[s.name].why == "not understood":
                try:
                    self.scope[s.name] = self._function(s) if isinstance(s, ast.FunctionDef) else self._class(s)
                except Unsupported as e:
                    self.errors.append(e)
                    self.scope[s.name] = Opaque("its definition has an error")
                if isinstance(self.scope[s.name], Opaque):  # its methods go too; _skipped reports them
                    self.functions = [f for f in self.functions if not (f.cls and f.cls.node is s)]
            elif self._decorated(s):
                self.errors.append(Unsupported(s, self.scope[s.name].why))
        self._skipped()

    def _skipped(self):
        """Nothing that asks to be verified may be left out silently."""
        seen = {id(f.node) for f in self.functions} | {id(e.node) for e in self.errors}
        whole = {(a.asname or a.name) for n in ast.walk(self.tree) if isinstance(n, ast.Import) for a in n.names if a.name == "pyverus"}
        marks = ("verify", "spec", "proof", "trusted", "rule")
        owner = {id(b): c for c in ast.walk(self.tree) if isinstance(c, ast.ClassDef) for b in c.body}
        for n in ast.walk(self.tree):
            if not isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)) or id(n) in seen:
                continue
            for d in n.decorator_list:
                f = d.func if isinstance(d, ast.Call) else d
                if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id in whole and f.attr in marks:
                    self.errors.append(Unsupported(n, f"{n.name} is not checked: write `from pyverus import *` and @{f.attr}"))
                elif self._deco(d)[0] in marks:
                    c = owner.get(id(n))
                    if c is not None and id(c) in seen:
                        break  # the error about its class says enough
                    x = self.scope.get(c.name) if c else None
                    why = f"class {c.name} is not supported: {x.why}" if isinstance(x, Opaque) else "only functions at the top level of a file and methods of top-level classes can be verified"
                    self.errors.append(Unsupported(n, f"{n.name} is not checked: {why}"))
                    break

    def _decorated(self, s):
        return any(self._deco(d)[0] in ("verify", "spec", "proof", "trusted", "rule") for d in s.decorator_list)

    def _module_value(self, v):
        if isinstance(v, ast.Call) and isinstance(v.func, ast.Name):
            b = self.scope.get(v.func.id)
            if isinstance(b, Builtin) and b.name == "py:TypeVar" and len(v.args) == 1 and not v.keywords:
                return VarT(v.args[0].value)
        ok = (ast.Constant, ast.UnaryOp, ast.BinOp, ast.Tuple, ast.Name, ast.Subscript, ast.operator, ast.unaryop, ast.expr_context)
        if all(isinstance(n, ok) for n in ast.walk(v)):
            # Either a constant or a type alias; decided by how it is used.
            return Alias(v, self) if self._looks_like_type(v) else Const(v, self)
        return Opaque("only simple constants and type aliases are understood at module level")

    def _looks_like_type(self, v):
        if isinstance(v, ast.BinOp) and isinstance(v.op, ast.BitOr):
            return True
        if isinstance(v, ast.Subscript):
            return True
        if isinstance(v, ast.Name):
            b = self.scope.get(v.id)
            return isinstance(b, (Alias, VarT)) or v.id in ("int", "bool", "str") or not isinstance(b, Const)
        return False

    def _library(self, name):
        """The contracts for a module of the standard library, or None."""
        if name not in LIBRARY or self.path.parent.joinpath(name + ".py").exists() and self.path.parent.name != "contracts":
            return None
        path = Path(__file__).parent / "contracts" / f"{name}.py"
        if path == self.path:
            return None
        if path not in self.cache:
            self.cache[path] = Module(path, f"pyverus.contracts.{name}", self.classes, self.loading, self.cache)
        return self.cache[path]

    def _import_from(self, s):
        mod = s.module or ""
        if mod == "__future__":
            return
        names = [(a.name, a.asname or a.name) for a in s.names]
        if mod == "pyverus" and not s.level:
            for n, as_ in [(n, n) for n in DSL] if names[0][0] == "*" else names:
                self._bind(as_, Builtin(n) if n in DSL else Opaque(f"pyverus has no `{n}`"))
            return
        known = {
            "dataclasses": {"dataclass", "field"}, "copy": {"deepcopy"},
            "typing": {"Optional", "Union", "List", "Dict", "Set", "Tuple", "TypeVar", *ABSTRACT},
            "collections.abc": set(ABSTRACT), "collections": {"deque", "Counter"},
        }  # fmt: skip
        if mod in known and not s.level:
            for n, as_ in names:
                self._bind(as_, Builtin(f"py:{n}") if n in known[mod] else Opaque(f"{mod}.{n} is not modelled"))
            return
        if mod == "pyverus.inputs" and not s.level:
            for _, as_ in names:
                self._bind(as_, Opaque("it only describes inputs for `pyverus test`"))
            return
        if not s.level and (lib := self._library(mod)):
            for n, as_ in names:
                self._bind(as_, lib.scope.get(n) if isinstance(lib.scope.get(n), FuncInfo) else Opaque(f"pyverus has no contract for {mod}.{n}; wrap it in a @tested or @trusted function"))
            return
        path = None
        if not s.level and mod.split(".")[0] == "pyverus":
            path = Path(__file__).parent.joinpath(*mod.split(".")[1:]).with_suffix(".py")
        else:
            base = self.path.parent
            for _ in range(max(0, s.level - 1)):
                base = base.parent
            path = base.joinpath(*mod.split(".")).with_suffix(".py") if mod else None
        if path is None or not path.exists():
            for _, as_ in names:
                self._bind(as_, Opaque(f"it comes from `{mod}`, which pyverus cannot see into; wrap it in a @tested or @trusted function"))
            return
        path = path.resolve()
        if path in self.loading:
            self.errors.append(Unsupported(s, "circular imports between verified modules are not supported"))
            return
        if path not in self.cache:
            self.cache[path] = Module(path, mod, self.classes, self.loading, self.cache)
        m = self.cache[path]
        for n, as_ in [(n, n) for n in m.scope if not n.startswith("_")] if names[0][0] == "*" else names:
            what = m.scope.get(n, Opaque(f"`{mod}` does not define it"))
            if names[0][0] == "*" and self.scope.get(as_) == what:
                continue
            self._bind(as_, what)

    # -- definitions
    def _deco(self, d):
        call = d if isinstance(d, ast.Call) else None
        f = call.func if call else d
        b = self.scope.get(f.id) if isinstance(f, ast.Name) else None
        kw = {k.arg: getattr(k.value, "value", None) for k in call.keywords} if call else {}
        return (b.name if isinstance(b, Builtin) else None), kw

    def _function(self, s, cls=None):
        marks, wrap = list(s.decorator_list), None
        if cls and marks and isinstance(marks[0], ast.Name) and marks[0].id in ("property", "staticmethod") and marks[0].id not in self.scope:
            wrap = marks.pop(0).id
        decos = [self._deco(d) for d in marks]
        names = [n for n, _ in decos]
        if "tested" in names:
            self.tested.append(f"{cls.name}.{s.name}" if cls else s.name)
            if len(decos) != 1 or cls or s.args.vararg or s.args.kwarg or s.name in DSL:
                return Opaque("this @tested function has a form that verified code cannot call")
        if not any(n in ("verify", "spec", "proof", "trusted", "tested", "rule") for n in names):
            return Opaque("it is not verified; decorate it with @verify, or with @tested or @trusted plus a contract")
        if len(decos) != 1:
            late = next((d.id for d in marks if isinstance(d, ast.Name) and d.id in ("property", "staticmethod")), None)
            raise Unsupported(s, f"write @{late} first, above the pyverus decorator" if late and cls and not wrap else "a verified function must have exactly one decorator")
        name, kw = decos[0]
        if name == "rule" and (not cls or wrap or len(s.args.args) != 1 or s.args.kwonlyargs or s.args.posonlyargs):
            raise Unsupported(s, "@rule is for methods with no parameters besides self")
        if s.name.startswith("__") and (wrap or name not in ("verify", "trusted")):
            raise Unsupported(s, f"{s.name} can only be @verify or @trusted")
        if cls and name == "proof":
            raise Unsupported(s, "write lemmas as module-level functions, not methods")
        if s.name in DSL:
            raise Unsupported(s, f"`{s.name}` is a pyverus keyword; choose another name")
        if name == "verify" and set(kw) - {"partial"}:
            raise Unsupported(s, "@verify only accepts partial=True")
        if s.args.vararg or s.args.kwarg:
            raise Unsupported(s, "*args and **kwargs are not supported")
        for t in getattr(s, "type_params", []):
            if not isinstance(t, ast.TypeVar) or t.bound and not (isinstance(t.bound, ast.Name) and self.scope.get(t.bound.id) == Builtin("py:Hashable")):
                raise Unsupported(s, "only plain type parameters such as [T] are supported")
        f = FuncInfo(
            f"{cls.name}.{s.name}" if cls else s.name, s, self,
            {"verify": "exec", "trusted": "exec", "tested": "exec", "rule": "spec"}.get(name, name),
            trusted=name in ("trusted", "tested"), tested=name == "tested", partial=bool(kw.get("partial")), cls=cls,
            prop=wrap == "property", static=wrap == "staticmethod", rule=name == "rule",
        )  # fmt: skip
        self.functions.append(f)
        return f

    def _class(self, s):
        if not s.decorator_list and len(s.bases) == 1 and not s.keywords and isinstance(s.bases[0], ast.Name):
            base = self.exception(s.bases[0].id)
            if base:
                if not all(is_docstring(b) or isinstance(b, ast.Pass) for b in s.body):
                    return Opaque("an exception class may only contain a docstring or `pass`")
                name = f"{self.name}:{s.name}"
                return Exc(name, base.ancestors | {name})
        names = [self._deco(d) for d in s.decorator_list]
        if not names:
            return self._plain_class(s)
        if len(names) != 1 or names[0][0] != "py:dataclass":
            return Opaque("only classes decorated with @dataclass are supported")
        kw = names[0][1]
        if set(kw) - {"frozen", "slots"} or any(v not in (True, False) for v in kw.values()):
            return Opaque("only the dataclass options frozen= and slots= are supported")
        if s.bases or s.keywords or getattr(s, "type_params", None):
            return Opaque("inheritance and generic classes are not supported; use a union such as `A | B`")
        if s.name in self.classes:
            raise Unsupported(s, f"another verified class is already called {s.name}")
        c = ClassInfo(s.name, s, self, bool(kw.get("frozen")))
        for b in s.body:
            if isinstance(b, ast.FunctionDef):
                if b.name.startswith("__") and b.name not in PLAIN_DUNDER[1:]:
                    return Opaque(f"it defines {b.name}, which changes how Python treats its objects")
                c.methods[b.name] = self._function(b, c)
            elif not (isinstance(b, ast.AnnAssign) and isinstance(b.target, ast.Name) or is_docstring(b) or isinstance(b, ast.Pass)):
                return Opaque("a class body may only contain annotated fields and methods")
        self.classes[s.name] = c
        return c

    def _plain_class(self, s):
        """A class with an __init__ of its own, instead of a dataclass."""
        if s.keywords or getattr(s, "type_params", None) or any(not (isinstance(b, ast.Name) and b.id == "object") for b in s.bases):
            return Opaque("inheritance and generic classes are not supported; use a union such as `A | B`")
        init = next((b for b in s.body if isinstance(b, ast.FunctionDef) and b.name == "__init__"), None)
        if init is None:
            return Opaque("it needs an __init__ with @verify, or has to be a @dataclass")
        if s.name in self.classes:
            raise Unsupported(s, f"another verified class is already called {s.name}")
        c = ClassInfo(s.name, s, self, False, plain=True)
        for b in s.body:
            if isinstance(b, ast.FunctionDef):
                if b.name.startswith("__") and b.name not in PLAIN_DUNDER:
                    return Opaque(f"it defines {b.name}, which pyverus does not support")
                if b.name in c.methods:
                    return Opaque(f"it defines {b.name} twice")
            elif isinstance(b, ast.AnnAssign) and isinstance(b.target, ast.Name) and b.value is None or is_docstring(b) or isinstance(b, ast.Pass):
                continue
            else:
                return Opaque("the body of a class may only contain methods and annotations such as `n: int`; set values in __init__")
            c.methods[b.name] = None
        for b in s.body:
            if isinstance(b, ast.FunctionDef):
                c.methods[b.name] = self._function(b, c)
        if not isinstance(c.methods["__init__"], FuncInfo):
            return Opaque("its __init__ is not verified; add @verify to it")
        self.classes[s.name] = c
        return c

    def _init_fields(self, c):
        """The fields of an ordinary class: annotated in the class, or set by `self.x = ...` in __init__."""
        init = c.node.body[[getattr(b, "name", "") for b in c.node.body].index("__init__")]
        params = init.args.posonlyargs + init.args.args + init.args.kwonlyargs
        me, notes = params[0].arg if params else "", {p.arg: p.annotation for p in params[1:]}
        have = {n for n, _ in c.fields}
        for s in init.body:
            t = s.targets[0] if isinstance(s, ast.Assign) and len(s.targets) == 1 else s.target if isinstance(s, ast.AnnAssign) and s.value else None
            if not (isinstance(t, ast.Attribute) and isinstance(t.value, ast.Name) and t.value.id == me) or t.attr in have:
                continue
            if isinstance(s, ast.AnnAssign):
                ty = self.type_of(s.annotation)
            elif isinstance(s.value, ast.Name) and notes.get(s.value.id) is not None:
                ty = self.type_of(notes[s.value.id])
            elif isinstance(s.value, ast.Constant) and type(s.value.value) in (int, bool, str):
                ty = Prim(type(s.value.value).__name__)
            else:
                raise Unsupported(s, f"the type of the field `{t.attr}` is not clear; write `self.{t.attr}: <type> = ...`")
            have.add(t.attr)
            c.fields.append((t.attr, ty))

    def _check_init(self, f):
        """No field may be used before it is set, and all have to be set. To keep this simple they
        are set by statements at the top level of __init__."""
        me, left = f.params[0][0], [n for n, _ in f.cls.fields]
        for s in f.body:
            direct = s.targets if isinstance(s, ast.Assign) else [s.target] if isinstance(s, ast.AnnAssign) and s.value else []
            sets = [t for t in direct if isinstance(t, ast.Attribute) and isinstance(t.value, ast.Name) and t.value.id == me]
            fine = {id(t.value) for t in sets}
            for n in ast.walk(s):
                if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id == me and n.attr not in left and n.attr in dict(f.cls.fields):
                    fine.add(id(n.value))
            for n in ast.walk(s):
                if isinstance(n, ast.Return):
                    raise Unsupported(n, "`return` in __init__ is not supported")
                if left and isinstance(n, ast.Name) and n.id == me and id(n) not in fine:
                    raise Unsupported(n, f"`{me}` is used here before all its fields are set; still missing: {', '.join(left)}")
            left = [x for x in left if x not in {t.attr for t in sets}]
        if left and not f.trusted:
            raise Unsupported(f.node, f"__init__ does not set {', '.join(f'self.{x}' for x in left)} (a field has to be set outside if, for, while and try)")

    # -- pass 2: types and contracts
    def _resolve(self):
        mine = [c for c in self.classes.values() if c.module is self]
        for c in mine:
            for b in c.node.body:
                if isinstance(b, ast.AnnAssign):
                    try:
                        c.fields.append((b.target.id, self.type_of(b.annotation)))
                        if b.value:
                            c.defaults[b.target.id] = b.value
                    except Unsupported as e:
                        self.errors.append(e)
                        self.scope[c.name] = Opaque("its definition has an error")
            if c.plain:
                try:
                    self._init_fields(c)
                except Unsupported as e:
                    self.errors.append(e)
                    self.scope[c.name] = Opaque("its definition has an error")
            taken = {n for n, _ in c.fields} & set(c.methods)
            hidden = [n for n in (*(n for n, _ in c.fields), *c.methods) if n.startswith("__") and not n.endswith("__")]
            if taken or hidden:
                why = f"`{min(taken)}` is both a field and a method" if taken else f"Python renames `{hidden[0]}`, because it starts with two underscores; use one"
                self.errors.append(Unsupported(c.node, why))
                self.scope[c.name] = Opaque("its definition has an error")
        for c in mine:
            for n, t in c.fields:
                self._try(lambda: self.check_type(t, c.node))
        for f in self.functions:
            if f.tested:
                try:  # any type is fine for `pyverus test`, but verified code can only use the simple ones
                    self._signature(f)
                except Unsupported as e:
                    self.scope[f.name] = Opaque(f"verified code cannot use this @tested function: {e.msg}")
            else:
                try:
                    self._signature(f)
                except Unsupported as e:
                    f.broken = True
                    self.errors.append(e)
        self.functions = [f for f in self.functions if not (f.tested and isinstance(self.scope.get(f.name), Opaque))]

    def _try(self, fn):
        try:
            fn()
        except Unsupported as e:
            self.errors.append(e)

    def _signature(self, f):
        a = f.node.args
        params = a.posonlyargs + a.args + a.kwonlyargs
        own = {t.name for t in getattr(f.node, "type_params", [])}
        for i, p in enumerate(params):
            if f.cls and i == 0 and not f.static:
                t = ClassT(f.cls.name)
            elif p.annotation is None:
                raise Unsupported(p, f"parameter `{p.arg}` of {f.name} needs a type annotation")
            else:
                t = self.type_of(p.annotation, own)
                self.check_type(t, p)
            f.params.append((p.arg, t))
        if f.cls and not params and not f.static:
            raise Unsupported(f.node, "a method needs a `self` parameter")
        if f.node.returns is not None:
            f.ret = self.type_of(f.node.returns, own)
            self.check_type(f.ret, f.node)
        elif f.mode == "spec":
            raise Unsupported(f.node, f"@spec function {f.name} needs a return annotation")
        pos = a.posonlyargs + a.args
        for p, d in list(zip(pos[len(pos) - len(a.defaults):], a.defaults)) + list(zip(a.kwonlyargs, a.kw_defaults)):
            if d is not None:
                if not isinstance(d, (ast.Constant, ast.UnaryOp)):
                    raise Unsupported(d, "only constants are supported as default values")
                f.defaults[p.arg] = d
        body = list(f.node.body)
        while body:
            if is_docstring(body[0]):
                body.pop(0)
                continue
            kind, call = ghost_call(body[0], {"requires", "ensures", "decreases", "modifies", "raises"}, self.scope)
            if kind is None:
                break
            body.pop(0)
            if call.keywords:
                raise Unsupported(call, f"{kind} takes no keyword arguments")
            if f.mode == "spec" and kind != "decreases":
                raise Unsupported(call, "@spec functions are total mathematical functions: only `decreases` is allowed")
            if kind == "requires":
                f.requires += [c for x in call.args for c in split_clauses(x)]
            elif kind == "ensures":
                f.ensures += [c for x in call.args for c in lambda_clauses(x)]
            elif kind == "decreases":
                f.decreases = list(call.args)
            elif kind == "raises":
                if len(call.args) != 2 or not isinstance(call.args[0], ast.Name):
                    raise Unsupported(call, "write raises(ExceptionName, condition)")
                exc = self.exception(call.args[0].id)
                if exc is None:
                    raise Unsupported(call.args[0], f"`{call.args[0].id}` is not an exception class pyverus knows")
                f.raises.append((dataclass_replace(exc, exact=False), call.args[1]))
            else:
                if f.mode != "exec":
                    raise Unsupported(call, "only executable functions can modify their arguments")
                for x in call.args:
                    if not isinstance(x, ast.Name) or x.id not in dict(f.params):
                        raise Unsupported(x, "modifies(...) takes parameter names")
                    if not self.is_mutable(dict(f.params)[x.id]):
                        raise Unsupported(x, f"`{x.id}` has an immutable type, so it cannot be modified")
                    f.modifies.append(x.id)
        f.body = body
        if f.prop and (len(params) != 1 or f.modifies):
            raise Unsupported(f.node, "a @property has no parameters and cannot modify anything")
        if f.rule and f.ret != BOOL:
            raise Unsupported(f.node, "a @rule has to return bool")
        if f.init:
            if f.ret != NONE:
                raise Unsupported(f.node, "__init__ returns None")
            if f.params[0][0] not in f.modifies:
                f.modifies.insert(0, f.params[0][0])
            self._check_init(f)
        for n in ast.walk(ast.Module(body, [])):
            kind, call = ghost_call(n, {"requires", "ensures", "modifies", "raises"}, self.scope)
            if kind:
                raise Unsupported(call, f"{kind}(...) must come first in the function body")

    # -- types
    def type_of(self, a, own=frozenset()) -> Ty:
        rec = lambda n: self.type_of(n, own)
        try:
            if isinstance(a, ast.Constant):
                if a.value is None:
                    return NONE
                if isinstance(a.value, str):
                    return rec(ast.copy_location(ast.parse(a.value, mode="eval").body, a))
            if isinstance(a, ast.BinOp) and isinstance(a.op, ast.BitOr):
                return make_union([rec(a.left), rec(a.right)])
            if isinstance(a, ast.Name):
                if a.id in own:
                    return VarT(a.id)
                b = self.scope.get(a.id)
                if b is None and a.id in ("int", "bool", "str"):
                    return Prim(a.id)
                if a.id == "float":
                    raise Unsupported(a, "floats are not supported: their rounding behaviour is not modelled")
                if isinstance(b, VarT):
                    return b
                if isinstance(b, ClassInfo):
                    return ClassT(b.name)
                if isinstance(b, Alias):
                    if b.busy:
                        raise Unsupported(a, f"type alias `{a.id}` refers to itself")
                    b.busy = True
                    try:
                        return b.module.type_of(b.node)
                    finally:
                        b.busy = False
                if isinstance(b, Opaque):
                    raise Unsupported(a, f"cannot use `{a.id}` as a type: {b.why}")
            if isinstance(a, ast.Subscript) and isinstance(a.value, ast.Name):
                b = self.scope.get(a.value.id)
                head = b.name[3:] if isinstance(b, Builtin) else a.value.id if b is None else ""
                args = a.slice.elts if isinstance(a.slice, ast.Tuple) else [a.slice]
                if head in ("list", "List") and len(args) == 1:
                    return ListT(rec(args[0]))
                if head in ("set", "Set") and len(args) == 1:
                    return SetT(rec(args[0]))
                if head in ("dict", "Dict") and len(args) == 2:
                    return DictT(rec(args[0]), rec(args[1]))
                # Read as list and dict: code that is verified never passes anything else.
                if head in ("Sequence", "Iterable", "Collection") and len(args) == 1:
                    return ListT(rec(args[0]))
                if head == "Mapping" and len(args) == 2:
                    return DictT(rec(args[0]), rec(args[1]))
                if head == "deque" and len(args) == 1:
                    return DequeT(rec(args[0]))
                if head == "Counter" and len(args) == 1:
                    return CounterT(rec(args[0]))
                if head in ("tuple", "Tuple"):
                    if any(isinstance(x, ast.Constant) and x.value is Ellipsis for x in args):
                        raise Unsupported(a, "variable-length tuples are not supported; use a list")
                    return TupleT(tuple(map(rec, args)))
                if head == "Optional" and len(args) == 1:
                    return make_union([rec(args[0]), NONE])
                if head == "Union":
                    return make_union(list(map(rec, args)))
        except ValueError as e:
            raise Unsupported(a, str(e))
        raise Unsupported(a, f"unsupported type `{ast.unparse(a)}`")

    def is_mutable(self, ty, seen=frozenset()):
        if isinstance(ty, (ListT, SetT, DictT, DequeT, CounterT)):
            return True
        if isinstance(ty, TupleT):
            return any(self.is_mutable(t, seen) for t in ty.elems)
        if isinstance(ty, UnionT):
            return any(self.is_mutable(t, seen) for t in ty.members)
        if isinstance(ty, ClassT) and ty.name not in seen:
            c = self.classes[ty.name]
            return not c.frozen or any(self.is_mutable(t, seen | {ty.name}) for _, t in c.fields)
        return False

    def check_type(self, ty, node):
        """Set elements and dict keys must be immutable, which here implies hashable."""
        for key, inner in [(ty.elem, [])] if isinstance(ty, (SetT, CounterT)) else [(ty.key, [ty.val])] if isinstance(ty, DictT) else []:
            if self.is_mutable(key):
                raise Unsupported(node, f"{key} is mutable, so it cannot be hashed (in {ty})")
            for t in (key, *inner):
                self.check_type(t, node)
        for t in ty.elems if isinstance(ty, TupleT) else ty.members if isinstance(ty, UnionT) else (ty.elem,) if isinstance(ty, (ListT, DequeT)) else ():
            self.check_type(t, node)

    # -- pass 3: recursion
    def _call_graph(self):
        """Groups of functions that may call each other. Over-approximate, which is safe:
        it can only make us ask for a termination proof that was not needed."""
        by_method = {}
        for f in self.functions:
            if f.cls:
                by_method.setdefault(f.node.name, []).append(f)
        edges = {}
        for f in self.functions:
            out = edges[f.key] = set()
            for n in ast.walk(f.node):
                if isinstance(n, ast.Name) and isinstance(self.scope.get(n.id), FuncInfo):
                    out.add(self.scope[n.id].key)
                elif isinstance(n, ast.Name) and isinstance(self.scope.get(n.id), ClassInfo):
                    out.update(g.key for g in by_method.get("__init__", []) if g.cls is self.scope[n.id])
                elif isinstance(n, ast.Name) and n.id == "len":
                    out.update(g.key for g in by_method.get("__len__", []))
                elif isinstance(n, (ast.In, ast.NotIn)):
                    out.update(g.key for g in by_method.get("__contains__", []))
                elif isinstance(n, ast.Attribute):
                    out.update(g.key for g in by_method.get(n.attr, []))

        def reach(k):
            seen, todo = set(), [k]
            while todo:
                for m in edges.get(todo.pop(), ()):
                    if m not in seen:
                        seen.add(m)
                        todo.append(m)
            return seen

        r = {k: reach(k) for k in edges}
        for f in self.functions:
            f.scc = frozenset(k for k in r[f.key] if f.key in r.get(k, ()))
            f.recursive = f.key in r[f.key]

    def exception(self, name) -> Exc | None:
        x = self.lookup(name)
        return x if isinstance(x, Exc) else builtin_exception(name) if isinstance(x, Builtin) and x.name == f"py:{name}" else None

    def lookup(self, name):
        if name in self.scope:
            return self.scope[name]
        return Builtin(f"py:{name}") if hasattr(builtins, name) else None
