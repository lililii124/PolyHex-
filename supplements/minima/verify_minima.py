"""Build the seven minimum-size modules and run Lean kernel replay.

Use a PolyHex v1.2.0 checkout and the Lean and Mathlib 4.14.0 toolchain.
By default the 519 base modules are also compiled from scratch.
"""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
NEW = ("PullBase", "PullContact", "PullCover", "PullQuad", "PullSkin", "PullMesh", "MeshMinima")
PINS = {
    "formal/audit.py": "7d7ccef67d0813567007a60e88c1cc63e6a2ab913ecf2d4f481534eca68cc9e1",
    "formal/audit-report.json": "f926305aa8d83c855df21c34002e677b93885a2dd76fdd4cc8453ecfc814f1a8",
    "KernelReplay.lean": "95354f870f2442a44cb6e0403563517693d7987aa8d1ce075e003d85fd58c56f",
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--base", type=Path, required=True, help="PolyHex v1.2.0 checkout")
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--lean", default="lean")
    p.add_argument("-j", "--jobs", type=int, default=3)
    p.add_argument("--objects", type=Path, help="reuse existing base .olean files")
    p.add_argument("--extension-only", action="store_true",
                   help="replay just the seven new modules against the base imports")
    args = p.parse_args()
    require(args.jobs > 0, "jobs must be positive")
    base = args.base.resolve()
    for path, expected in PINS.items():
        require(sha256((base / path).read_bytes()).hexdigest() == expected, path)
    sys.path.insert(0, str(base / "formal"))
    import audit

    saved = json.loads((base / "formal/audit-report.json").read_bytes())
    rows = {r["name"]: r for r in saved["modules"]}
    mods = audit.discover()
    require(len(rows) == 519 and rows.keys() == mods.keys(), "base modules")
    for name, mod in mods.items():
        require(sha256(mod.raw).hexdigest() == rows[name]["sha256"], name)
    for name in NEW:
        file = Path(name + ".lean")
        mods[name] = audit.inspect_source(file, (HERE / file).read_bytes())
    graph, _ = audit.plan(mods, False)
    order = list(TopologicalSorter({n: sorted(graph[n]) for n in sorted(graph)}).static_order())
    libs = audit.mathlib_paths(args.mathlib.resolve())
    lean = shutil.which(args.lean)
    require(lean, "Lean executable unavailable")
    lean = os.path.abspath(lean)
    with tempfile.TemporaryDirectory(prefix="polyhex-minima-") as root:
        src, out = Path(root) / "src", Path(root) / "out"
        src.mkdir()
        out.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out, *libs])))
        env.pop("LEAN_SRC_PATH", None)
        env.setdefault("ELAN_TOOLCHAIN", "leanprover/lean4:v4.14.0")
        env["PATH"] = os.path.dirname(lean) + os.pathsep + env.get("PATH", "")
        version = subprocess.check_output([lean, "--short-version"], cwd=src, env=env, text=True)
        require(version.strip() == "4.14.0", "requires Lean 4.14.0")
        for name, mod in mods.items():
            dest = src / mod.path
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(mod.raw)
            if args.objects and name in rows:
                rel = mod.path.with_suffix(".olean")
                (out / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(args.objects / rel, out / rel)
        if args.objects:
            print("Reusing 519 base objects. All base source hashes match v1.2.0.", flush=True)
        pending = set(NEW) if args.objects else set(graph)
        sorter = TopologicalSorter({n: graph[n] & pending for n in pending})
        sorter.prepare()
        done, tasks = {}, {}
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            while sorter.is_active():
                for name in sorter.get_ready():
                    future = pool.submit(audit.build, lean, env, src, out, mods[name])
                    tasks[future] = name
                for future in wait(tasks, return_when=FIRST_COMPLETED).done:
                    name = tasks.pop(future)
                    done[name] = future.result()
                    if name in rows:
                        require(done[name] == rows[name], "base audit mismatch in " + name)
                    sorter.done(name)
                    if len(done) % 25 == 0 or len(done) == len(pending):
                        print("Rebuilt", len(done), "of", len(pending), flush=True)
        require(set(done) == pending, "incomplete build")
        for name in NEW:
            for d in done[name]["declarations"]:
                print(d["name"], ", ".join(d["axioms"]) or "axiom-free")
        client = Path("CheckMinima.lean")
        raw = (HERE / client).read_bytes()
        audit.inspect_source(client, raw)
        (src / client).write_bytes(raw)
        check = subprocess.run([lean, "-j1", "-DwarningAsError=true", client.name],
                               cwd=src, env=env, capture_output=True)
        require(not check.returncode and not check.stderr,
                (check.stderr + check.stdout[-3000:]).decode("utf-8", "replace"))
        transcript = check.stdout.decode("utf-8").replace("\r\n", "\n")
        require(transcript == (HERE / "client-check.txt").read_text(encoding="utf-8"),
                "different client check transcript")
        print("Matched CheckMinima.lean client transcript", flush=True)
        replay = [n for n in order if n in NEW] if args.extension_only else order
        (src / "order.txt").write_text("".join(n + "\n" for n in replay), encoding="utf-8")
        shutil.copyfile(base / "KernelReplay.lean", src / "KernelReplay.lean")
        env["LEAN_SYSROOT"] = subprocess.check_output(
            [lean, "--print-prefix"], cwd=src, env=env, text=True).strip()
        if not args.extension_only:
            env["LEAN_PATH"] = os.pathsep.join(map(str, libs))
        print("Replaying", len(replay), "modules", flush=True)
        run = subprocess.run([lean, "-j1", "-DwarningAsError=true", "--run", "KernelReplay.lean",
                              str(out), "order.txt"], cwd=src, env=env, capture_output=True)
        require(not run.returncode and not run.stderr,
                (run.stderr + run.stdout[-3000:]).decode("utf-8", "replace"))
        result = run.stdout.decode("utf-8").replace("\r\n", "\n")
        print(result, end="")
        require("Kernel replay passed" in result, "replay incomplete")
        if not args.extension_only:
            require(result == (HERE / "kernel-replay.txt").read_text(encoding="utf-8"),
                    "different kernel replay transcript")


if __name__ == "__main__":
    main()
