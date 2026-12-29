"""Command line: `pyverus check file.py`, `pyverus test file.py`, `pyverus erase file.py`."""
from __future__ import annotations

import argparse
import ast
import concurrent.futures as cf
import dataclasses
import json
import os
import sys
import time
from pathlib import Path

from . import __version__, strict
from .frontend import Builtin, FuncInfo, Module
from .runtime import Eraser
from .solve import Diagnostic, Result, unsupported, verify_function

COLORS = {"red": 31, "green": 32, "yellow": 33, "blue": 34, "bold": 1}


def paint(text, color):
    return f"\x1b[{COLORS[color]}m{text}\x1b[0m" if sys.stdout.isatty() and "NO_COLOR" not in os.environ else text


def frame(path, line, col, end_col, source, label=""):
    try:
        path = os.path.relpath(path) if not os.path.relpath(path).startswith("../..") else path
    except ValueError:
        pass
    pad = " " * len(str(line))
    under = " " * col + "^" * (end_col - col)
    return f"{pad}--> {path}:{line}:{col + 1}\n{pad} |\n{line} | {source}\n{pad} | {paint(under, 'blue')} {label}".rstrip()


def render(d: Diagnostic) -> str:
    head = {"error": "error", "timeout": "error (Z3 ran out of time)", "unsupported": "error (not accepted)", "warning": "warning"}[d.kind]
    out = [f"{paint(head, 'yellow' if d.kind == 'warning' else 'red')}: {paint(d.msg, 'bold')}", frame(d.path, d.line, d.col, d.end_col, d.source)]
    if d.note:
        out.append(frame(*d.note[1:], label=d.note[0]))
    if d.values:
        out.append("  possible counterexample (Z3's best guess, may be spurious):")
        out += [f"    {n} = {t}" for n, t in d.values]
    if d.known:
        out.append("  pyverus knows this here:")
        out += [f"    {label}: {text}  (line {line})" for label, text, line in d.known[-12:]]
    return "\n".join(out)


def check_file(path, timeout=10.0, only=None, smt_dir=None):
    """Verify every decorated function in one file -> (file-level diagnostics, [Result])"""
    m = Module(path)
    fns = [f for f in m.functions if not f.tested and not f.broken and (not only or f.name == only)]
    return [unsupported(e, m) for e in all_errors(m)], [verify_function(f, timeout, smt_dir) for f in fns]


def all_errors(m):
    out = []
    for x in [m, *m.cache.values()]:
        for e in x.errors:
            e.module = e.module or x
            out.append(e)
    return out


def _job(args):
    path, name, timeout, smt_dir = args
    m = Module(path)
    return verify_function(next(f for f in m.functions if f.name == name), timeout, smt_dir)


def cmd_check(a):
    start, results, file_diags, imported, tested = time.time(), [], [], set(), []
    jobs, original = [], None
    if a.contract:
        a.no_cheating = True
        if len(a.files) != 1:
            print(f"{paint('error', 'red')}: --contract compares one file with its original")
            return 2
        try:
            original = Module(a.contract)
        except (SyntaxError, OSError) as e:
            print(f"{paint('error', 'red')}: cannot read {a.contract}: {e}")
            return 2
    for path in a.files:
        try:
            m = Module(path)
        except (SyntaxError, OSError) as e:
            print(f"{paint('error', 'red')}: cannot read {path}: {e}")
            return 2
        if a.function and not any(f.name == a.function for f in m.functions):
            full = [f.name for f in m.functions if f.name.endswith("." + a.function)]
            a.function = full[0] if len(full) == 1 else a.function
        file_diags += [unsupported(e, m) for e in all_errors(m)]
        if original:
            file_diags += strict.compare(m, original)
        if a.no_cheating:
            file_diags += strict.cheats(m, original)
        jobs += [(path, f.name, a.timeout, a.log_smt) for f in m.functions if not f.tested and (not a.function or f.name == a.function) and not f.broken]
        tested += [n for n in m.tested if not a.function or n == a.function]
        imported |= {x.path for x in m.cache.values()}
    if a.function and not jobs and not tested:
        print(f"{paint('error', 'red')}: no verified function called {a.function}")
        return 2
    if a.log_smt:
        os.makedirs(a.log_smt, exist_ok=True)
    if a.jobs > 1 and len(jobs) > 1:
        with cf.ProcessPoolExecutor(a.jobs) as ex:
            results = list(ex.map(_job, jobs))
    else:
        results = [_job(j) for j in jobs]

    unchecked = sorted(imported - {Path(p).resolve() for p in a.files})
    if a.no_cheating:
        ours = Path(__file__).parent
        for p in [p for p in unchecked if not p.is_relative_to(ours)]:
            file_diags.append(Diagnostic("error", f"this file is imported but not checked; add it to the command", str(p), 1, 0, 1, ""))
        for r in results:
            if r.empty:
                r.ok = False
                for d in r.diagnostics:
                    d.kind = "error" if "contradict each other" in d.msg else d.kind
        if not results and not file_diags:
            print(f"{paint('error', 'red')}: nothing was verified")
            return 1
    failed = [r for r in results if not r.ok]
    code = 1 if failed or file_diags else 0
    if a.json:
        print(json.dumps({"ok": code == 0, "file_errors": [dataclasses.asdict(d) for d in file_diags], "tested_only": tested, "functions": [dataclasses.asdict(r) for r in results]}, indent=1))
        return code
    for d in [*file_diags, *(d for r in results for d in r.diagnostics)]:
        if a.short:
            clause = f" [clause on line {d.note[2]}: {d.note[5].strip()}]" if d.note else ""
            print(f"{d.path}:{d.line}:{d.col + 1}: {'warning' if d.kind == 'warning' else 'error'}: {d.msg}{clause}")
        else:
            print(render(d) + "\n")
    if a.verbose:
        for r in results:
            state = "trusted" if r.trusted else "ok" if r.ok else "FAILED"
            print(f"  {state:8}{r.mode:6}{r.name:32}{r.obligations:4} obligations {r.seconds:7.2f}s")
    trusted = [r.name for r in results if r.trusted]
    if trusted:
        print(f"note: contracts believed without proof (@trusted): {', '.join(trusted)}")
    if tested:
        print(f"note: not proved, only tested by `pyverus test` (@tested): {', '.join(tested)}")
    for r in results:
        if r.assumes:
            print(f"note: {r.name} contains {r.assumes} assume(...) statement(s), believed without proof")
        if r.partial:
            print(f"note: {r.name} is @verify(partial=True): it may run forever")
    library = [p for p in unchecked if p.parent == Path(__file__).parent / "contracts"]
    if library:
        print(f"note: contracts of the standard library believed without proof: {', '.join(p.stem for p in library)}")
    for p in unchecked:
        if p.is_relative_to(Path(__file__).parent):
            continue
        print(f"note: contracts imported from {p} were used but not checked in this run")
    n = sum(r.ok and not r.trusted for r in results)
    errs = len(failed) + len(file_diags)
    if not results and not file_diags and not tested:
        print("note: no functions decorated with @verify, @spec or @proof were found")
    print(paint(f"verification results: {n} verified, {errs} errors", "green" if code == 0 else "red") + f" ({time.time() - start:.1f}s)")
    return code


def cmd_audit(a):
    from . import audit

    start, jobs = time.time(), []
    for path in a.files:
        try:
            m = Module(path)
        except (SyntaxError, OSError) as e:
            print(f"{paint('error', 'red')}: cannot read {path}: {e}")
            return 2
        if errs := all_errors(m):
            print(render(unsupported(errs[0], m)) + f"\n\nfix this first; see `pyverus check {path}`")
            return 2
        jobs += [(path, f.name, a.timeout, a.changes) for f in m.functions if f.mode == "exec" and not f.trusted and (not a.function or f.name == a.function)]
    if not jobs:
        print(f"{paint('error', 'red')}: no @verify function" + (f" called {a.function}" if a.function else "") + " was found")
        return 2
    if a.jobs > 1 and len(jobs) > 1:
        with cf.ProcessPoolExecutor(a.jobs) as ex:
            outs = list(ex.map(audit.audit_job, jobs))
    else:
        outs = list(map(audit.audit_job, jobs))
    code = 1 if any(o.verdict in ("weak", "unproved") for o in outs) else 0
    if a.json:
        print(json.dumps({"ok": code == 0, "functions": [dataclasses.asdict(o) for o in outs]}, indent=1))
        return code
    for o in outs:
        if o.verdict not in ("weak", "unproved"):
            continue
        print(f"{paint('weak contract' if o.verdict == 'weak' else 'error', 'yellow' if o.verdict == 'weak' else 'red')}: {paint(f'{o.name}: {o.msg}', 'bold')}")
        print(frame(o.path, o.line, o.col, o.end_col, o.source))
        for c in o.changes:
            print(f"  this change also keeps the contract: {c.what}  (line {c.line})")
            if c.values:
                print("    " + ", ".join(f"{n} = {v}" for n, v in c.values))
            print(f"    now:    {c.now}\n    before: {c.before}")
        print()
    if a.verbose:
        for o in outs:
            print(f"  {o.verdict:9}{o.name:32}{o.tried:4} changes {o.seconds:7.2f}s")
    for o in outs:
        for note in o.notes:
            print(f"note: {o.name}: {note}")
    n = {v: sum(o.verdict == v for o in outs) for v in ("exact", "no gap", "unclear", "weak", "unproved")}
    print(paint(f"audit results: {n['exact']} exact, {n['no gap']} without a gap found, {n['weak']} weak" + (f", {n['unclear']} unclear" if n["unclear"] else "") + (f", {n['unproved']} not proved" if n["unproved"] else ""), "green" if code == 0 else "red") + f" ({time.time() - start:.1f}s)")
    return code


def cmd_test(a):
    from . import testing

    start, outs = time.time(), []
    for path in a.files:
        try:
            fns = testing.load(path)
        except Exception as e:
            print(f"{paint('error', 'red')}: cannot run {path}: {type(e).__name__}: {e}")
            return 2
        outs += [testing.run_tests(f, a.inputs, a.limit) for f in fns if not a.function or f.__name__ == a.function]
    code = 1 if any(not o.ok for o in outs) or not outs else 0
    if a.json:
        print(json.dumps({"ok": code == 0, "functions": [dataclasses.asdict(o) for o in outs]}, indent=1))
        return code
    for o in outs:
        if o.ok:
            continue
        if a.short:
            print(f"{o.path}:{o.line}:{o.col + 1}: error: {o.name}: {o.msg}" + (f" [input: {', '.join(f'{n} = {v}' for n, v in o.values)}]" if o.values else ""))
            continue
        print(f"{paint('error', 'red')}: {paint(f'{o.name}: {o.msg}', 'bold')}")
        print(frame(o.path, o.line, o.col, o.end_col, o.source))
        if o.values:
            print("  with this input:")
            print("\n".join(f"    {n} = {v}" for n, v in o.values))
        print()
    if a.verbose:
        for o in outs:
            print(f"  {'passed' if o.ok else 'FAILED':8}{o.name:32}{o.inputs:5} inputs {o.seconds:7.2f}s")
    for o in outs:
        for note in o.notes:
            print(f"note: {o.name}: {note}")
    if not outs:
        print("note: no functions decorated with @tested were found")
    good = sum(o.ok for o in outs)
    print(paint(f"test results: {good} passed (tested, not proved), {len(outs) - good} failed", "green" if code == 0 else "red") + f" ({time.time() - start:.1f}s)")
    return code


def cmd_watch(a):
    """Verify, then again each time one of the files is saved."""
    stamp = lambda: [os.stat(p).st_mtime_ns if os.path.exists(p) else 0 for p in a.files]
    try:
        while True:
            seen = stamp()
            print(f"pyverus: checking {', '.join(a.files)}", flush=True)
            cmd_check(a)
            print("pyverus: waiting for changes (Ctrl-C to stop)", flush=True)
            while stamp() == seen:
                time.sleep(0.4)
    except KeyboardInterrupt:
        return 0


def cmd_erase(a):
    m = Module(a.file)
    ghosts = {f.node for f in m.functions if f.mode != "exec"}

    def kind(name):
        x = m.scope.get(name)
        if isinstance(x, FuncInfo) and x.mode == "proof":
            return "proof"
        return x.name if isinstance(x, Builtin) and not x.name.startswith("py:") else None

    er = Eraser(kind)

    def clean(body):
        out = []
        for s in body:
            if s in ghosts or isinstance(s, ast.ImportFrom) and s.module in ("pyverus", "pyverus.inputs", "pyverus.lib"):
                continue
            if isinstance(s, ast.FunctionDef) and any(m._deco(d)[0] == "tested" for d in s.decorator_list):
                Eraser(kind, keep_asserts=True).function(s)
                s.decorator_list = [d for d in s.decorator_list if m._deco(d)[0] != "tested"]
            elif isinstance(s, ast.ClassDef):
                s.body = clean(s.body) or [ast.Pass()]
            elif isinstance(s, ast.FunctionDef) and any(f.node is s for f in m.functions):
                er.function(s).decorator_list = [d for d in s.decorator_list if isinstance(d, ast.Name) and d.id in ("property", "staticmethod")]
            out.append(s)
        return out

    notes = {a.asname or a.name for s in m.tree.body if isinstance(s, ast.ImportFrom) and s.module == "pyverus.inputs" for a in s.names}

    class Plain(ast.NodeTransformer):  # Annotated[T, array(...)] -> T
        def visit_Subscript(self, n):
            self.generic_visit(n)
            if isinstance(n.value, ast.Name) and n.value.id == "Annotated" and isinstance(n.slice, ast.Tuple):
                keep = [e for e in n.slice.elts if not (isinstance(e, ast.Call) and isinstance(e.func, ast.Name) and (e.func.id in notes or "*" in notes and e.func.id in ("array", "columns", "between")))]
                return keep[0] if len(keep) == 1 else ast.copy_location(ast.Subscript(n.value, ast.Tuple(keep, ast.Load()), n.ctx), n)
            return n

    m.tree.body = clean(m.tree.body)
    if notes:
        m.tree = Plain().visit(m.tree)
    text = ast.unparse(ast.fix_missing_locations(m.tree)) + "\n"
    if a.output:
        Path(a.output).write_text(text)
    else:
        print(text, end="")
    return 0


def main(argv=None):
    p = argparse.ArgumentParser(prog="pyverus", description="Prove that Python functions meet their contracts.")
    p.add_argument("--version", action="version", version=f"pyverus {__version__}")
    sub = p.add_subparsers(dest="cmd", required=True)
    c = sub.add_parser("check", help="verify the decorated functions in some files")
    c.add_argument("files", nargs="+")
    c.add_argument("-f", "--function", help="only this function (methods are written Class.method)")
    c.add_argument("-t", "--timeout", type=float, default=10, help="seconds per proof obligation (default 10)")
    c.add_argument("-j", "--jobs", type=int, default=1, help="functions to verify at the same time")
    c.add_argument("-v", "--verbose", action="store_true", help="list every function")
    c.add_argument("--json", action="store_true", help="machine-readable output")
    c.add_argument("--log-smt", metavar="DIR", help="write each query to Z3 as an .smt2 file")
    c.add_argument("--short", action="store_true", help="one line per problem, for editors")
    c.add_argument("-w", "--watch", action="store_true", help="verify again whenever a file is saved")
    c.add_argument("--no-cheating", action="store_true", help="also fail on everything that is believed instead of proved: assume, @trusted, @tested, partial=True, functions without @verify")
    c.add_argument("--contract", metavar="ORIGINAL", help="also fail if the contracts in the file differ from those in ORIGINAL (implies --no-cheating)")
    c.set_defaults(run=lambda a: cmd_watch(a) if a.watch else cmd_check(a))
    u = sub.add_parser("audit", help="look for contracts that are too weak: change the code and see whether it still verifies (this executes the files)")
    u.add_argument("files", nargs="+")
    u.add_argument("-f", "--function", help="only this function (methods are written Class.method)")
    u.add_argument("-t", "--timeout", type=float, default=1, help="seconds per proof obligation (default 1)")
    u.add_argument("-j", "--jobs", type=int, default=1, help="functions to audit at the same time")
    u.add_argument("-m", "--changes", type=int, default=40, help="changes to try for each function (default 40)")
    u.add_argument("-v", "--verbose", action="store_true", help="list every function")
    u.add_argument("--json", action="store_true", help="machine-readable output")
    u.set_defaults(run=cmd_audit)
    k = sub.add_parser("skill", help="print instructions for an LLM that writes code to be verified")
    k.set_defaults(run=lambda a: print((Path(__file__).parent / "SKILL.md").read_text(), end="") or 0)
    t = sub.add_parser("test", help="run @tested functions on generated inputs, looking for one that breaks the contract (this executes the files)")
    t.add_argument("files", nargs="+")
    t.add_argument("-f", "--function", help="only this function")
    t.add_argument("-n", "--inputs", type=int, default=200, help="inputs to try for each function (default 200)")
    t.add_argument("-l", "--limit", type=float, default=10, help="seconds that one call may take (default 10)")
    t.add_argument("-v", "--verbose", action="store_true", help="list every function")
    t.add_argument("--json", action="store_true", help="machine-readable output")
    t.add_argument("--short", action="store_true", help="one line per problem, for editors")
    t.set_defaults(run=cmd_test)
    e = sub.add_parser("erase", help="print the file as plain Python, without any annotations")
    e.add_argument("file")
    e.add_argument("-o", "--output")
    e.set_defaults(run=cmd_erase)
    a = p.parse_args(argv)
    return a.run(a)


if __name__ == "__main__":
    sys.exit(main())
