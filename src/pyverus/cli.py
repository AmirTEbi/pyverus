"""Command line: `pyverus check file.py`, `pyverus erase file.py`."""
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

from . import __version__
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
    return "\n".join(out)


def check_file(path, timeout=10.0, only=None, smt_dir=None):
    """Verify every decorated function in one file -> (file-level diagnostics, [Result])"""
    m = Module(path)
    fns = [f for f in m.functions if not only or f.name == only]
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
    start, results, file_diags, imported = time.time(), [], [], set()
    jobs = []
    for path in a.files:
        try:
            m = Module(path)
        except (SyntaxError, OSError) as e:
            print(f"{paint('error', 'red')}: cannot read {path}: {e}")
            return 2
        file_diags += [unsupported(e, m) for e in all_errors(m)]
        bad = {id(e.node) for e in m.errors}
        jobs += [(path, f.name, a.timeout, a.log_smt) for f in m.functions if (not a.function or f.name == a.function) and id(f.node) not in bad]
        imported |= {x.path for x in m.cache.values()}
    if a.function and not jobs:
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
    failed = [r for r in results if not r.ok]
    code = 1 if failed or file_diags else 0
    if a.json:
        print(json.dumps({"ok": code == 0, "file_errors": [dataclasses.asdict(d) for d in file_diags], "functions": [dataclasses.asdict(r) for r in results]}, indent=1))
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
    for r in results:
        if r.assumes:
            print(f"note: {r.name} contains {r.assumes} assume(...) statement(s), believed without proof")
    for p in unchecked:
        print(f"note: contracts imported from {p} were used but not checked in this run")
    n = sum(r.ok and not r.trusted for r in results)
    errs = len(failed) + len(file_diags)
    if not results and not file_diags:
        print("note: no functions decorated with @verify, @spec or @proof were found")
    print(paint(f"verification results: {n} verified, {errs} errors", "green" if code == 0 else "red") + f" ({time.time() - start:.1f}s)")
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
            if s in ghosts or isinstance(s, ast.ImportFrom) and s.module == "pyverus":
                continue
            if isinstance(s, ast.ClassDef):
                s.body = clean(s.body) or [ast.Pass()]
            elif isinstance(s, ast.FunctionDef) and any(f.node is s for f in m.functions):
                er.function(s).decorator_list = []
            out.append(s)
        return out

    m.tree.body = clean(m.tree.body)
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
    c.set_defaults(run=lambda a: cmd_watch(a) if a.watch else cmd_check(a))
    e = sub.add_parser("erase", help="print the file as plain Python, without any annotations")
    e.add_argument("file")
    e.add_argument("-o", "--output")
    e.set_defaults(run=cmd_erase)
    a = p.parse_args(argv)
    return a.run(a)


if __name__ == "__main__":
    sys.exit(main())
