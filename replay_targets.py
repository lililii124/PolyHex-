"""Rebuild the full PolyHex proof, test its types, and ask Lean to replay it.

Python 3.11, Lean 4.14.0 and a matching prebuilt Mathlib checkout are
required. This script makes no network requests. Use --olean only to
diagnose an existing build. A default run creates an empty build tree.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import redirect_stdout
from graphlib import TopologicalSorter
from hashlib import sha256
import io
import json
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(str(message))


def verify_manifest():
    files = set()
    for line in (BASE / "SHA256SUMS").read_text("utf-8").splitlines():
        digest, path = line.split("  ", 1)
        f = (BASE / path).resolve()
        require(f.is_relative_to(BASE) and path not in files, path)
        require(sha256(f.read_bytes()).hexdigest() == digest, path)
        files.add(path)
    for path in ("KernelReplay.lean", "CheckTargets.lean", "CheckScope.lean",
                 "scope-checks.txt", "formal/audit.py",
                 "formal/audit-report.json", "kernel-replay.txt", "lean-targets.txt"):
        require(path in files, path)
    print("Verified", len(files), "manifest entries", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    p.add_argument("-j", "--jobs", type=int, default=3)
    p.add_argument("--olean", type=Path, help="reuse object files and skip the source rebuild")
    args = p.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    verify_manifest()
    lean = shutil.which(args.lean)
    require(lean, "Lean executable unavailable")
    lean = os.path.abspath(lean)
    formal = BASE / "formal"
    sys.path.insert(0, str(formal))
    import audit

    saved = json.loads((formal / "audit-report.json").read_bytes())
    require(saved["ok"] and saved["mode"] == "full" and not saved["skipped"], "audit mode")
    desired = {r["name"]: r for r in saved["modules"]}
    mods = audit.discover()
    graph, _ = audit.plan(mods, False)
    require(set(desired) == set(graph), "module names")
    for n, m in mods.items():
        require(sha256(m.raw).hexdigest() == desired[n]["sha256"], m.path)
    with redirect_stdout(io.StringIO()) as log:
        runpy.run_path(str(formal / "check.py"))["compare_tables"]()
    require(log.getvalue().splitlines() == saved["tables"], "paper tables")
    libs = audit.mathlib_paths(args.mathlib.resolve())

    with tempfile.TemporaryDirectory(prefix="polyhex-") as td:
        tmp = Path(td)
        out = args.olean.resolve() if args.olean else tmp / "olean"
        src = tmp / "src"
        src.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
        env.pop("LEAN_SRC_PATH", None)
        env.setdefault("ELAN_TOOLCHAIN", "leanprover/lean4:v" + audit.VERSION)
        env["PATH"] = os.path.dirname(lean) + os.pathsep + env.get("PATH", "")
        version = subprocess.check_output([lean, "--short-version"], env=env, cwd=src, text=True)
        require(version.strip() == audit.VERSION == saved["lean"], "toolchain version")
        if args.olean is None:
            out.mkdir()
            for m in mods.values():
                file = src / m.path
                file.parent.mkdir(parents=True, exist_ok=True)
                file.write_bytes(m.raw)
            order = TopologicalSorter(graph)
            order.prepare()
            tasks = {}
            done = 0
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                while order.is_active():
                    for n in order.get_ready():
                        tasks[pool.submit(audit.build, lean, env, src, out, mods[n])] = n
                    for f in wait(tasks, return_when=FIRST_COMPLETED).done:
                        n = tasks.pop(f)
                        require(f.result() == desired[n], "declaration or digest mismatch in " + n)
                        order.done(n)
                        done += 1
                        if done % 25 == 0 or done == len(graph):
                            print("Rebuilt", done, "of", len(graph), flush=True)
            require(done == len(graph), "missing source builds")
        else:
            for n, m in mods.items():
                require((out / m.path.with_suffix(".olean")).is_file(), n)
            print("Explicit --olean mode. No source rebuild in this invocation.", flush=True)
        totals = {k: sum(row[k] for row in desired.values())
                  for k in ("selected", "axiom_free", "standard")}
        require(saved["totals"] == {"modules": len(mods), **totals}, "report totals")

        def run(name, argv, transcript, path):
            shutil.copyfile(BASE / name, src / name)
            r = subprocess.run([lean, "-j1", "-DwarningAsError=true", *argv],
                               cwd=src, env=path, capture_output=True)
            require(r.returncode == 0 and not r.stderr,
                    (r.stderr + r.stdout[-3000:]).decode("utf-8", "replace"))
            require(r.stdout.replace(b"\r\n", b"\n") ==
                    (BASE / transcript).read_bytes().replace(b"\r\n", b"\n"),
                    "unexpected output from " + name)
            print("Matched", transcript, flush=True)

        run("CheckTargets.lean", ["CheckTargets.lean"], "lean-targets.txt", env)
        run("CheckScope.lean", ["CheckScope.lean"], "scope-checks.txt", env)
        ordered = TopologicalSorter({n: sorted(graph[n]) for n in sorted(graph)}).static_order()
        (src / "modules.txt").write_text("".join(n + "\n" for n in ordered),
                                         encoding="utf-8")
        only_libraries = dict(env, LEAN_PATH=os.pathsep.join(map(str, libs)))
        only_libraries["LEAN_SYSROOT"] = subprocess.check_output(
            [lean, "--print-prefix"], env=env, cwd=src, text=True).strip()
        print("Replaying logical declarations in the Lean kernel", flush=True)
        run("KernelReplay.lean", ["--run", "KernelReplay.lean", str(out), "modules.txt"],
            "kernel-replay.txt", only_libraries)


if __name__ == "__main__":
    main()
