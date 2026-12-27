"""From an oriented quadrilateral boundary to a small mesh or indexed plan.

auto tries a small direct search, then a strict kernel, then a tetrahedral
decomposition. General starts from the boundary alone. Seed accepts an
existing conforming tetrahedralization. Never writes a bulk volume mesh.
"""
from pathlib import Path
import argparse, json

import coarse, front, prism, solve, rings
from verify_hex import verify
from prism import need


def boundary(data):
    need(not data.get("locked"), "locks would require a constrained construction")
    q = data["boundary"]
    need(q and len(q) % 2 == 0, "even nonempty shell required")
    for f in q:
        need(
            len(f) == 4 and all(type(i) is int and 0 <= i < len(data["points"]) for i in f),
            "bad index",
        )
    used = sorted({i for loop in q for i in loop})
    index = {v: k for k, v in enumerate(used)}
    pts = [tuple(front.rational(x) for x in data["points"][i]) for i in used]
    need(all(len(p) == 3 for p in pts), "use 3D coordinates")
    faces = [[index[i] for i in f] for f in q]
    for f in faces:
        prism.base_weights(tuple(pts[i] for i in f))
    return dict(points=pts, boundary=faces)


def triangulate(src):
    from relative_tet import tetrahedralize

    triangles = [t for a, b, c, d in src["boundary"] for t in ((a, b, c), (a, c, d))]
    stats = {}
    p, t = tetrahedralize(src["points"], triangles, stats=stats)
    return dict(points=p, tetrahedra=t, boundary=src["boundary"]), stats


def run(data, mode="auto", index=None):
    need(mode in ("auto", "general", "seed"), "unknown mode")
    need(index is None or (type(index) is int and index >= 0), "invalid index")
    model = boundary(data)
    answer = {}

    def selected(cell):
        check = verify([cell])
        answer.update(index=index, points=cell, cell_volume=str(check["volume"]))

    if mode == "auto":
        if len(model["boundary"]) <= 72 and len(model["points"]) <= 180:
            cells, stats = front.find_mesh(model)
            lifted = 0
            if cells is None:
                shell, volume = front.read_boundary(model)
                reduced, ops = rings.reduce(shell)
                if ops:
                    coarse_cells, _ = front.find_mesh(reduced)
                    if coarse_cells and len(coarse_cells) + 5 * len(ops) <= 200:
                        try:
                            cells, stats = rings.restore(coarse_cells, ops, shell, volume)
                        except ValueError:
                            # The chosen reduction can fail the six-cell test.
                            cells = None
                        else:
                            lifted = len(ops)
            if cells is not None:
                if index is not None:
                    need(index < len(cells), "missing cell")
                    selected(cells[index])
                g = stats["geometry"]
                return dict(
                    method="rings" if lifted else "direct",
                    rings=lifted,
                    cells=len(cells),
                    vertices=g["vertices"],
                    volume=str(g["volume"]),
                    prescribed_quads=g["boundary_faces"],
                    checked_pairs=stats["contacts"]["pairs"],
                    **answer
                )
        if len(model["boundary"]) <= 60:
            try:
                prism.coordinates(model)
            except ValueError:
                pass
            else:
                plan, stats = solve.optimize(model)
                if index is not None:
                    need(index < stats["cells"], "missing cell")
                    selected(prism.cell(plan, index))
                return dict(
                    method="star", prescribed_quads=len(model["boundary"]), **stats, **answer
                )
    extra = {}
    if mode == "general" or mode == "auto":
        data, seed_stats = triangulate(model)
        extra["preparation"] = seed_stats
    start = 0

    def visit(i, item):
        nonlocal start
        n = item["_cells"]
        if index is not None and start <= index < start + n:
            selected(prism.cell(item, index - start))
            answer["parent"] = i
        start += n

    info = coarse.assemble(data, visit)
    need(start == info["implicit_cells"] and (index is None or index < start), "missing cell")
    info["expanded_cells"] = int(index is not None)
    return dict(
        method=mode if mode == "seed" else "general", cells=start, **info, **extra, **answer
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("file", type=Path, nargs="?", default=prism.ROOT / "warped.json")
    a.add_argument("--mode", choices=["auto", "general", "seed"], default="auto")
    a.add_argument("--cell", type=int)
    args = a.parse_args()
    print(
        json.dumps(
            run(json.loads(args.file.read_bytes()), args.mode, args.cell), default=str, indent=2
        )
    )
