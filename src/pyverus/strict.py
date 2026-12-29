"""`pyverus check --no-cheating` and `--contract`: refuse everything that makes a proof mean less
than it seems to. Meant for code written by someone else, such as an LLM.

Nothing here affects what is proved. It only looks at how the file is written."""
from __future__ import annotations

import ast
import copy
import sys

from .frontend import Module, Opaque, ghost_call, is_docstring
from .solve import Diagnostic, location

CONTRACT = {"requires", "ensures", "decreases", "modifies", "raises"}


def problem(m, node, msg):
    return Diagnostic("error", msg, *location(m, node))


def is_main(s):
    """if __name__ == "__main__": runs only when the file itself is started."""
    return isinstance(s, ast.If) and not s.orelse and ast.dump(s.test) in MAIN


MAIN = {ast.dump(ast.parse(t, mode="eval").body) for t in ('__name__ == "__main__"', '"__main__" == __name__')}


def text(node):
    """The code, without comments or layout."""
    return ast.dump(node)


def functions(m):
    """name -> definition, for all functions and methods, decorated or not"""
    out = {}
    for s in m.tree.body:
        if isinstance(s, ast.FunctionDef):
            out[s.name] = s
        elif isinstance(s, ast.ClassDef):
            out.update({f"{s.name}.{b.name}": b for b in s.body if isinstance(b, ast.FunctionDef)})
    return out


def kind(m, node):
    return next((k for k in (m._deco(d)[0] for d in node.decorator_list) if k in ("verify", "spec", "proof", "trusted", "tested", "rule")), None)


def cheats(m: Module, original: Module | None = None) -> list[Diagnostic]:
    """Everything in the file that is believed instead of proved. What the original already
    contains is accepted: its author is the one who asks."""
    out, theirs = [], functions(original) if original else {}
    lines = {text(s) for s in original.tree.body} if original else set()
    for name, f in functions(m).items():
        k, old = kind(m, f), theirs.get(name)
        same = old is not None and text(old) == text(f)
        if k is None and not same:
            out.append(problem(m, f, f"{name} is not verified: it has no @verify"))
        elif k == "trusted" and not same:
            out.append(problem(m, f, f"{name} is @trusted: its contract is believed without proof"))
        elif k == "tested" and not (old and kind(original, old) == "tested"):
            out.append(problem(m, f, f"{name} is @tested: its contract is not proved"))
        if k == "verify" and not same:
            if any(kw.get("partial") for _, kw in map(m._deco, f.decorator_list)) and not (old and text_of(old.decorator_list) == text_of(f.decorator_list)):
                out.append(problem(m, f, f"{name} is @verify(partial=True): it may run forever, and then its promises mean nothing"))
        if not same:
            for n in ast.walk(f):
                if ghost_call(n, {"assume"}, m.scope)[0]:
                    out.append(problem(m, n, "assume(...) is believed without proof"))
    for s in m.tree.body:
        if is_docstring(s) or is_main(s) or isinstance(s, (ast.FunctionDef, ast.TypeAlias)) or text(s) in lines:
            continue
        if isinstance(s, (ast.Import, ast.ImportFrom)):
            for name in unseen(m, s):
                out.append(problem(m, s, f"importing `{name}` runs code that pyverus does not check"))
            continue
        if isinstance(s, ast.ClassDef):
            x = m.scope.get(s.name)
            if isinstance(x, Opaque):
                out.append(problem(m, s, f"class {s.name} is not verified: {x.why}"))
        elif not (isinstance(s, (ast.Assign, ast.AnnAssign)) and not any(isinstance(n, ast.Call) for n in ast.walk(s)) and all(isinstance(t, ast.Name) for t in getattr(s, "targets", [getattr(s, "target", None)]))
                  or isinstance(s, ast.Assign) and plain(m, s)):
            out.append(problem(m, s, "this code runs when the file is imported, but it is not verified"))
    return out


def unseen(m, s):
    """Imported modules that are neither part of Python nor read by pyverus itself."""
    def ours(name):
        top = name.split(".")[0]
        here = m.path.parent / top
        return top == "pyverus" or top in sys.stdlib_module_names and not here.exists() and not here.with_suffix(".py").exists()

    if isinstance(s, ast.Import):
        return [a.name for a in s.names if not ours(a.name)]
    # files that `from x import y` finds are in m.cache; they have to be checked too
    read = {p for p in m.cache}
    base = m.path.parent
    for _ in range(max(0, s.level - 1)):
        base = base.parent
    found = base.joinpath(*(s.module or "").split(".")).with_suffix(".py").resolve() if s.module else None
    return [] if found in read or not s.level and ours(s.module) else ["." * s.level + (s.module or "")]


def plain(m, s):
    """T = TypeVar("T")"""
    t = s.targets[0]
    return len(s.targets) == 1 and isinstance(t, ast.Name) and t.id in m.scope and not isinstance(m.scope[t.id], Opaque)


def text_of(nodes):
    return [text(n) for n in nodes]


def shell(m, f):
    """A function without its body: decorators, signature and contract."""
    g = copy.copy(f)
    g.body = []
    for s in f.body:
        if is_docstring(s):
            continue
        if not ghost_call(s, CONTRACT, m.scope)[0]:
            break
        g.body.append(s)
    return g


def free_names(tree):
    """Names that refer to something outside the function that uses them."""
    out = set()
    for s in tree.body:
        parts = [b for b in s.body if isinstance(b, ast.FunctionDef)] + [s] if isinstance(s, ast.ClassDef) else [s]
        for p in parts:
            own = {n.arg for n in ast.walk(p) if isinstance(n, ast.arg)} | {n.id for n in ast.walk(p) if isinstance(n, ast.Name) and isinstance(n.ctx, ast.Store)}
            out |= {n.id for n in ast.walk(p) if isinstance(n, ast.Name)} - own
    return out


def where_bound(m, name):
    for s in m.tree.body:
        for n in [s] if isinstance(s, (ast.FunctionDef, ast.ClassDef)) else ast.walk(s):
            if getattr(n, "name", None) == name or getattr(n, "id", None) == name or any((a.asname or a.name) in (name, "*") for a in getattr(n, "names", []) if isinstance(a, ast.alias)):
                return s


def compare(m: Module, original: Module) -> list[Diagnostic]:
    """Every way in which the meaning of the original contracts was changed. Bodies of @verify and
    @proof functions may differ, and new functions may be added; nothing else."""
    out, new, old = [], functions(m), functions(original)
    top = m.tree.body[0] if m.tree.body else m.tree
    for name, f in old.items():
        g, k = new.get(name), kind(original, f)
        if g is None:
            out.append(problem(m, top, f"{name} is missing"))
        elif k in ("verify", "proof", "tested"):
            a, b = shell(original, f), shell(m, g)
            if text(a) != text(b):
                was = {text(s) for s in a.body}
                now = {text(s) for s in b.body}
                gone = [ast.unparse(s) for s in a.body if text(s) not in now]
                extra = [s for s in b.body if text(s) not in was]
                what = f"{ast.unparse(extra[0])} was added" if extra and not gone else f"{gone[0]} is missing or was changed" if gone else "the signature, decorator or order of clauses is different"
                out.append(problem(m, extra[0] if extra else g, f"the contract of {name} is not the original one: {what}"))
        elif text(f) != text(g):
            out.append(problem(m, g, f"{name} was changed; only the bodies of @verify, @proof and @tested functions may change"))
    for name, g in new.items():
        if kind(m, g) == "rule" and name not in old and name.split(".")[0] in {s.name for s in original.tree.body if isinstance(s, ast.ClassDef)}:
            out.append(problem(m, g, f"{name} is a new @rule, which adds a requirement to every function that takes a {name.split('.')[0]}"))
    here = {text(s) for s in m.tree.body}
    for s in original.tree.body:
        if isinstance(s, ast.ClassDef):
            c = next((x for x in m.tree.body if isinstance(x, ast.ClassDef) and x.name == s.name), None)
            strip = lambda c: text(ast.ClassDef(c.name, c.bases, c.keywords, [b for b in c.body if not isinstance(b, ast.FunctionDef) and not is_docstring(b)], c.decorator_list, getattr(c, "type_params", [])))
            if c is None or strip(c) != strip(s):
                out.append(problem(m, c or top, f"class {s.name} {'is missing' if c is None else 'was changed; only the bodies of its methods may change'}"))
        elif not (isinstance(s, ast.FunctionDef) or is_docstring(s) or is_main(s) or text(s) in here):
            out.append(problem(m, top, f"this line of the original is missing or was changed: {ast.unparse(s).splitlines()[0]}"))
    # A new definition may not change what the original contracts mean, for example a new `max`.
    for n in sorted(free_names(original.tree)):
        a, b = original.scope.get(n), m.scope.get(n)
        if b is not None and (a is None or isinstance(b, Opaque) and not isinstance(a, Opaque)):
            why = "the original uses that name with its usual meaning" if a is None else b.why
            out.append(problem(m, where_bound(m, n) or top, f"`{n}` is defined here, but {why}"))
    count = {}
    for s in m.tree.body:
        if isinstance(s, (ast.FunctionDef, ast.ClassDef)):
            count[s.name] = count.get(s.name, 0) + 1
            if count[s.name] == 2:
                out.append(problem(m, s, f"`{s.name}` is defined twice"))
    return out
