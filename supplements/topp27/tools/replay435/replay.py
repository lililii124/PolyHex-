"""Replay PolyHex project objects using Lean 4.35, in a separate process."""
import argparse
from graphlib import TopologicalSorter
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
from tools.serial import run435
from tools.replay435 import coverage435

LEAN = ROOT / "tools/lean-4.35.0-windows/bin/lean.exe"
LIB = ROOT / "tools/mathlib4-4.35.0"
WORK = ROOT / "work/port435"
RUNNER = HERE / "KernelReplay435.lean"
ENTRY = "PolyHex.Prescribed.Unnumbered."
REQUIRED = (
    "alternates_of_simply_connected", "all_boundary_cycles_even",
    "boundary_parity_of_simply_connected", "cycles_iff_even_of_simply_connected",
    "topp27", "topp27_sufficiency", "topp27_simultaneous", "topp27_explicit_geometry"
)


def require(cond, message):
    if not cond:
        raise ValueError(str(message))


def digest(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for buf in iter(lambda: stream.read(262144), b""):
            h.update(buf)
    return h.hexdigest()


def modules(args):
    if args.modules_list is not None:
        names = [s.strip() for s in args.modules_list.read_text("utf-8-sig").splitlines() if s.strip()]
        mode = "explicit"
    else:
        paths = {p.stem: p for p in args.src.glob("*.lean")}
        deps = {}
        for n, path in paths.items():
            imports = re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z_0-9.]+)",
                                 path.read_text("utf-8-sig"))
            deps[n] = sorted(set(imports) & paths.keys())
        if args.target:
            mode = "diagnostic"
            chosen = set()
            pending = list(args.target)
            while pending:
                n = pending.pop()
                require(n in paths, "No such source module: " + n)
                if n not in chosen:
                    chosen.add(n)
                    pending.extend(deps[n])
        else:
            mode = "full"
            baseline = {p.stem for p in (ROOT / "baseline/formal").glob("*.lean")}
            new = {p.stem for p in (ROOT / "core/formal").glob("Topp*.lean")}
            new |= {p.stem for p in (ROOT / "lean").glob("*.lean")
                    if p.stem not in ("Quick", "CheckTOPP27")}
            require(len(baseline) == 519 and len(new) == 23 and not baseline & new, "Source inventory")
            chosen = baseline | new
            if args.with_signature:
                chosen.add("CheckTOPP27")
            require(chosen <= paths.keys(), "Missing port sources: " + str(sorted(chosen - paths.keys())))
        require(all(set(deps[n]) <= chosen for n in chosen), "Incomplete local dependency list")
        names = list(TopologicalSorter({n: deps[n] for n in sorted(chosen)}).static_order())
    require(names and len(names) == len(set(names)), "Empty or repeated module")
    for n in names:
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", n), "Expected unqualified module name: " + n)
    return names, mode


def inventory(src, objs, names):
    data = {}
    for n in names:
        obj = objs / (n + ".olean")
        source = src / (n + ".lean")
        require(obj.is_file(), "Missing object: " + obj.name)
        item = {obj.name: digest(obj)}
        if source.is_file():
            item[source.name] = digest(source)
        for suffix in (".server", ".private"):
            part = obj.with_name(obj.name + suffix)
            if part.exists():
                item[part.name] = digest(part)
        data[n] = item
    return data


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--lean", type=Path, default=LEAN)
    cli.add_argument("--mathlib", type=Path, default=LIB)
    cli.add_argument("--src", type=Path, default=WORK / "src")
    cli.add_argument("--olean", type=Path, default=WORK / "olean")
    cli.add_argument("--out", type=Path, default=WORK / "replay")
    grp = cli.add_mutually_exclusive_group()
    grp.add_argument("--modules-list", type=Path, help="One project module name per line in dependency order")
    grp.add_argument("--target", action="append", help="Diagnostic subset with dependencies. Repeatable.")
    grp.add_argument("--with-signature", action="store_true", help="Include CheckTOPP27.olean in full replay")
    cli.add_argument("--groups", type=Path, help="Grouped build plan. Requires --modules-list and the clean ledger.")
    cli.add_argument("--port-src", type=Path, default=WORK / "src", help="Separate 4.35 source files before grouping")
    cli.add_argument("--require-topp27", action="store_true", help="Require all eight theorem names in custom runs")
    cli.add_argument("--plan", action="store_true", help="Print module order only, without accessing Lean")
    args = cli.parse_args()
    names, mode = modules(args)
    if args.groups is not None:
        require(mode == "explicit", "--groups requires --modules-list")
        mode = "grouped"
    need_targets = mode in ("full", "grouped") or args.require_topp27
    if args.plan:
        if args.groups is not None:
            coverage435.sources(ROOT, args.groups, args.port_src, args.src, names)
        print("\n".join(names))
        return
    lean = args.lean.resolve()
    mathlib = args.mathlib.resolve()
    obj = args.olean.resolve()
    src = args.src.resolve()
    out = args.out.resolve()
    require((mathlib / "lean-toolchain").read_text("utf-8-sig").strip().split(":")[-1] == "v4.35.0",
            "Expected matching Mathlib")
    libs = [mathlib / ".lake/build/lib/lean", *sorted(mathlib.glob(".lake/packages/*/.lake/build/lib/lean"))]
    require((libs[0] / "Mathlib").is_dir(), "Missing Mathlib cache")
    require(all(path.resolve() not in (src, obj) for path in libs), "Project directory on search path")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)))
    env.pop("LEAN_SRC_PATH", None)
    env.pop("LEAN_SYSROOT", None)
    env["PATH"] = str(lean.parent) + os.pathsep + env["PATH"]
    out.mkdir(parents=True, exist_ok=False)
    listing = out / "modules.txt"
    listing.write_bytes("".join(n + "\n" for n in names).encode())
    trace = out / "trace.txt"
    env["POLYHEX_REPLAY_LOG"] = str(trace)
    command = [lean, "-j1", "--run", RUNNER, obj, listing]
    if need_targets:
        command.append("--require-topp27")
    env["LEAN_SYSROOT"] = subprocess.check_output([lean, "--print-prefix"], cwd=out, env=env,
                                                   text=True).strip()
    before = inventory(src, obj, names)
    if args.groups is not None:
        targets = [ENTRY + n for n in REQUIRED]
        coverage = coverage435.audit(ROOT, args.groups, args.port_src, src, names, before, targets)
        (out / "group-coverage.json").write_bytes((json.dumps(coverage, indent=2) + "\n").encode())
    report = dict(scope=mode, require_topp27=need_targets, runner_sha256=digest(RUNNER),
                  modules_sha256=digest(listing), inventory=before)
    (out / "inputs.json").write_bytes((json.dumps(report, indent=2) + "\n").encode())
    proc = run435(command, label="replay435", cwd=out, env=env, full=True)
    text = proc.stdout.decode("utf-8", errors="replace").replace("\r\n", "\n")
    (out / "replay.txt").write_bytes(text.encode())
    print(text, flush=True)
    require(proc.returncode == 0, "Lean replay failed")
    require(before == inventory(src, obj, names) and report["runner_sha256"] == digest(RUNNER)
            and report["modules_sha256"] == digest(listing), "Replay inputs changed during run")
    if args.groups is not None:
        require(coverage == coverage435.audit(ROOT, args.groups, args.port_src, src, names, before, targets),
                "Build evidence changed during run")
    rows = [line.split() for line in trace.read_text("utf-8-sig").splitlines()]
    require([r[0] for r in rows] == names and all(len(r) == 3 for r in rows), "Replay trace mismatch")
    require("Project modules " + str(len(names)) in text.splitlines(), "Module count mismatch")
    require("Distinct project declarations " + str(sum(int(r[1]) for r in rows)) in text.splitlines(),
            "Declaration count mismatch")
    require(text.strip().endswith("Kernel replay passed"), "Incomplete replay")
    if need_targets:
        for name in REQUIRED:
            require("Replayed theorem " + ENTRY + name in text.splitlines(), "Missing " + name)
        require("Axioms [Classical.choice, Quot.sound, propext]" in text.splitlines(), "Axiom list mismatch")
    (out / "PASS.txt").write_text(f"Replay passed, scope {mode}, {len(names)} modules\n", encoding="utf8")


if __name__ == "__main__":
    main()
