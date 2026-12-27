#!/usr/bin/env python3
"""Rebuild the local Lean 4.14.0 sources and audit their selected declarations.

Python 3.9+, standard library only. Example from the project root:

    python formal/audit.py --lean lean --mathlib /path/to/mathlib4 --json audit.json
    python formal/audit.py --stdlib-only

The compiler and installed library exports are trusted inputs. The source
policy targets this project's declarative Lean files. It is not a sandbox
for running arbitrary third-party code.
"""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import redirect_stdout
from dataclasses import dataclass
from graphlib import TopologicalSorter
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
VERSION = "4.14.0"
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}
CORE = {"Init", "Std", "Lean"}
LIBRARIES = {"Mathlib", "Batteries", "Aesop", "Qq", "Cli", "Plausible",
             "ProofWidgets", "LeanSearchClient", "ImportGraph"}
NAME = r"[^\W\d][\w'!?]*(?:\.[^\W\d][\w'!?]*)*"
IMPORT = re.compile(rf"\s*import\s+({NAME})\s*")
PRINT = re.compile(rf"([ \t]*)#print\s+axioms\s+({NAME})\s*")
REPORT = re.compile(r"'(.+)' (?:does not depend on any axioms|"
                    r"depends on axioms:\s*\[([^\]]+)\])")
# Disallow placeholders, foreign declarations, trust shortcuts, and commands
# which could change elaboration, install code, or synthesize diagnostics.
FORBIDDEN = re.compile(
    r"\b(?:sorry|sorryAx|admit|axioms?|constant|unsafe\w*|partial|opaque|extern|"
    r"native_decide|ofReduceBool|ofReduceNat|reduceBool|reduceNat|trustCompiler|"
    r"implemented_by|implementedBy|extern_impl|mkSorry\w*|addDecl|addAndCompile|"
    r"run_cmd|run_tac|run_elab|runIO|evalTactic|elab|elab_rules|macro|macro_rules|"
    r"syntax|declare_syntax_cat|initialize|builtin_initialize|register_option|"
    r"register_builtin_option|command_elab|tactic_elab|builtin\w*|"
    r"unhygienic|native|implementedExternally)\b|[«»]|#\s*[^\W\d]"
)


@dataclass
class Module:
    name: str
    path: Path
    raw: bytes
    has_proofs: bool
    imports: list
    selected: dict


def strip_comments(text):
    """Mask nested Lean comments and ordinary strings, preserving positions."""
    out = list(text)
    i = depth = 0
    while i < len(text):
        start = i
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth:
            if text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                i += 1
        elif text.startswith("--", i):
            i = text.find("\n", i)
            if i < 0:
                i = len(text)
        elif text[i] == '"':
            if i and text[i - 1] in "!#":
                raise ValueError("interpolated or raw strings are outside the source policy")
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            if i >= len(text):
                raise ValueError("unterminated string")
            i += 1
        else:
            i += 1
            continue
        for k in range(start, i):
            if text[k] != "\n":
                out[k] = " "
    if depth:
        raise ValueError("unterminated block comment")
    return "".join(out)


def inspect_source(path, raw):
    name = ".".join(path.with_suffix("").parts)
    if not re.fullmatch(NAME, name) or name.split(".")[0] in CORE | LIBRARIES:
        raise ValueError(f"invalid or reserved local module name {name}")
    text = strip_comments(raw.decode("utf-8-sig").replace("\r\n", "\n"))
    imports, selected = [], {}
    for num, line in enumerate(text.split("\n"), 1):
        found = IMPORT.fullmatch(line)
        if found:
            imports.append(found[1])
            continue
        item = PRINT.fullmatch(line)
        if item:
            selected[num] = (len(item[1]), item[2])
            continue
        if re.search(r"\bimport\b", line):
            raise ValueError(f"{path}:{num}: expected one simple import per line")
        if re.search(r"\bset_option\b", line) and not re.fullmatch(
                r"\s*set_option\s+(?:maxHeartbeats|maxRecDepth)\s+\d+(\s+in)?\s*", line):
            raise ValueError(f"{path}:{num}: unsupported compiler option")
        bad = FORBIDDEN.search(line)
        if bad:
            raise ValueError(f"{path}:{num}: rejected token {bad[0]!r}")
    proofs = bool(re.search(r"\b(?:theorem|lemma)\b", text))
    return Module(name, path, raw, proofs, imports, selected)


def discover():
    modules = {}
    for src in sorted(HERE.rglob("*.lean")):
        if src.is_symlink() or not src.resolve().is_relative_to(HERE):
            raise ValueError(f"expected a local source file: {src}")
        item = inspect_source(src.relative_to(HERE), src.read_bytes())
        if item.name in modules:
            raise ValueError(f"duplicate module {item.name}")
        modules[item.name] = item
    if not modules:
        raise ValueError("no local Lean sources")
    return modules


def plan(modules, stdlib_only):
    graph = {}
    external = set()
    for name, source in modules.items():
        graph[name] = set()
        for dep in source.imports:
            if dep in modules:
                graph[name].add(dep)
            elif dep.split(".")[0] in LIBRARIES:
                external.add(name)
            elif dep.split(".")[0] not in CORE:
                raise ValueError(f"{source.path}: missing local import {dep}")
    ordered = list(TopologicalSorter(graph).static_order())
    for name in ordered:
        if graph[name] & external:
            external.add(name)
    chosen = {name: graph[name] for name in ordered if not stdlib_only or name not in external}
    if not chosen:
        raise ValueError("no modules in the requested mode")
    for name in chosen:
        item = modules[name]
        if item.has_proofs and not item.selected:
            raise ValueError(f"{item.path}: no selected declarations")
    return chosen, bool(external) and not stdlib_only


def mathlib_paths(root):
    """Accept the checkout, a versioned installation directory, or its parent."""
    bases = [root] if root else [HERE.parent / ".lake/packages/mathlib", HERE.parent / "mathlib4"]
    for base in bases:
        for sub in ("", "v4.14", "v4.14.0", "mathlib4-4.14.0", "mathlib4-v4.14.0"):
            path = (base / sub).expanduser().resolve()
            lib = path / ".lake/build/lib"
            if (lib / "lean/Mathlib").is_dir():
                lib = lib / "lean"
            if not (lib / "Mathlib").is_dir():
                continue
            toolchain = path / "lean-toolchain"
            if toolchain.exists():
                version = toolchain.read_text(encoding="utf-8-sig").strip()
                if version.split(":")[-1].lstrip("v") != VERSION:
                    raise ValueError(f"Mathlib requests {version}, expected Lean {VERSION}")
            libs = [lib]
            for dep in sorted((path / ".lake/packages").glob("*/.lake/build/lib")):
                if dep.is_dir():
                    libs.append(dep / "lean" if (dep / "lean").is_dir() else dep)
            return libs
    raise ValueError("specify --mathlib with a built Mathlib v4.14.0 root or use --stdlib-only")


def check_report(source, result):
    if result.stderr.strip():
        raise ValueError(f"{source.path}: compiler stderr\n{result.stderr.strip()}")
    declarations = {}
    names = set()
    for line in result.stdout.split("\n"):
        if not line.strip():
            continue
        try:
            msg = json.loads(line)
        except json.JSONDecodeError as exc:
            raise ValueError(f"{source.path}: unexpected compiler output {line}") from exc
        data = msg.get("data", "")
        pos = msg.get("pos", {})
        num, col = pos.get("line"), pos.get("column")
        loc = f"{source.path}:{num}:{col}"
        if msg.get("severity") != "information":
            raise ValueError(f"{loc}: {msg.get('severity')}: {data}")
        match = REPORT.fullmatch(data)
        if (not match or Path(msg["fileName"]) != source.path or num not in source.selected
                or col != source.selected[num][0] or num in declarations):
            raise ValueError(f"{loc}: unexpected diagnostic {data}")
        requested = source.selected[num][1].removeprefix("_root_.")
        resolved = match[1]
        if resolved in names or not ("." + resolved).endswith("." + requested):
            raise ValueError(f"{loc}: check for {requested} returned {resolved} or a duplicate")
        deps = [a.strip() for a in match[2].split(",")] if match[2] else []
        extra = set(deps) - FOUNDATIONS
        if extra:
            raise ValueError(f"{loc}: {resolved} depends on {sorted(extra)}")
        names.add(resolved)
        declarations[num] = {"line": num, "name": resolved, "axioms": deps}
    if result.returncode:
        raise ValueError(f"{source.path}: compiler exit status {result.returncode}")
    missing = source.selected.keys() - declarations.keys()
    if missing:
        raise ValueError(f"{source.path}: missing #print results on lines {sorted(missing)}")
    return [declarations[n] for n in sorted(declarations)]


def build(lean, env, src, out, module):
    target = out / module.path.with_suffix(".olean")
    target.parent.mkdir(parents=True, exist_ok=True)
    result = subprocess.run(
        [lean, "-j1", "--json", "-DwarningAsError=true", "-o", str(target), module.path.as_posix()],
        cwd=src, env=env, capture_output=True, encoding="utf-8")
    items = check_report(module, result)
    if not target.is_file():
        raise ValueError(f"{module.name}: missing compiled output")
    free = sum(not item["axioms"] for item in items)
    return {"name": module.name, "imports": module.imports, "sha256": sha256(module.raw).hexdigest(),
            "selected": len(items), "axiom_free": free, "standard": len(items) - free,
            "declarations": items}


def audit(args):
    lean = shutil.which(args.lean)
    if not lean:
        raise ValueError(f"Lean executable not found: {args.lean}")
    lean = os.path.abspath(lean)
    modules = discover()
    graph, needs_mathlib = plan(modules, args.stdlib_only)
    libs = mathlib_paths(args.mathlib) if needs_mathlib else []
    # Reuse the public manuscript-to-Lean comparison without writing a Python cache.
    with redirect_stdout(StringIO()) as log:
        runpy.run_path(str(HERE / "check.py"))["compare_tables"]()
    tables = log.getvalue().splitlines()
    results = {}
    if Path(tempfile.gettempdir()).resolve().is_relative_to(HERE):
        raise ValueError("choose a system temporary directory outside formal")
    with tempfile.TemporaryDirectory(prefix="polyhex-audit-") as tmp:
        src, out = Path(tmp) / "src", Path(tmp) / "olean"
        out.mkdir()
        for name in graph:
            dest = src / modules[name].path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(modules[name].raw)
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
        env.pop("LEAN_SRC_PATH", None)
        # An elan proxy runs in a temporary directory, outside the source
        # tree. Keep the local toolchain pin in force for those subprocesses.
        env.setdefault("ELAN_TOOLCHAIN", "leanprover/lean4:v" + VERSION)
        version = subprocess.run([lean, "--short-version"], env=env, cwd=src,
                                 capture_output=True, encoding="utf-8")
        if version.returncode or version.stderr.strip() or version.stdout.strip() != VERSION:
            raise ValueError(f"expected Lean {VERSION}, got {version.stdout}{version.stderr}")
        order = TopologicalSorter(graph)
        order.prepare()
        running = {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while order.is_active():
                for name in order.get_ready():
                    running[pool.submit(build, lean, env, src, out, modules[name])] = name
                for future in wait(running, return_when=FIRST_COMPLETED).done:
                    name = running.pop(future)
                    try:
                        row = results[name] = future.result()
                    except Exception:
                        for task in running:
                            task.cancel()
                        raise
                    order.done(name)
                    if args.verbose:
                        print(f"{name}: {row['axiom_free']} axiom-free, "
                              f"{row['standard']} standard", file=sys.stderr, flush=True)
                        for item in row["declarations"]:
                            print(" ", item["name"], ", ".join(item["axioms"]) or "none",
                                  file=sys.stderr)
    rows = [results[name] for name in sorted(graph)]
    totals = {k: sum(row[k] for row in rows) for k in ("selected", "axiom_free", "standard")}
    return {"ok": True, "lean": VERSION, "mode": "stdlib" if args.stdlib_only else "full",
            "tables": tables, "modules": rows, "skipped": sorted(modules.keys() - graph.keys()),
            "totals": {"modules": len(rows), **totals}}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--lean", default="lean", help="path to the Lean 4.14.0 executable")
    parser.add_argument("--mathlib", type=Path, default=os.getenv("MATHLIB"),
                        help="Mathlib v4.14.0 root with compiled .lake exports (default: MATHLIB)")
    parser.add_argument("-j", "--jobs", "--workers", type=int, default=3, help="parallel builds (default: 3)")
    parser.add_argument("--stdlib-only", action="store_true",
                        help="exclude modules importing Mathlib or its packages, including transitively")
    parser.add_argument("--verbose", action="store_true", help="list checks on stderr")
    parser.add_argument("--json", nargs="?", const="-", metavar="FILE",
                        help="write a JSON report (default destination: stdout)")
    parser.add_argument("--compare", type=Path, metavar="FILE",
                        help="require the complete rebuilt report to match a saved audit")
    args = parser.parse_args()
    if args.compare and args.json and args.compare.resolve() == Path(args.json).resolve():
        parser.error("choose distinct paths for the saved report and the new result")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        report = audit(args)
        if args.compare:
            reference = json.loads(args.compare.read_text(encoding="utf-8-sig"))
            if reference != report:
                raise ValueError(f"rebuilt declarations or sources differ from {args.compare}")
    except (OSError, ValueError, KeyError, IndexError, SyntaxError) as exc:
        report = {"ok": False, "error": str(exc)}
    if args.json:
        payload = json.dumps(report, indent=2) + "\n"
        if args.json == "-":
            sys.stdout.write(payload)
        else:
            Path(args.json).write_text(payload, encoding="utf-8")
    if args.json != "-":
        if report["ok"]:
            print(*report["tables"], sep="\n")
            t = report["totals"]
            print(f"Lean {VERSION} ({report['mode']}): {t['modules']} modules, "
                  f"{t['selected']} checks, {t['axiom_free']} axiom-free, {t['standard']} standard.")
        else:
            print("Audit failed:", report["error"], file=sys.stderr)
    return 0 if report["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
