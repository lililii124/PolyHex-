"""Exact streaming verification. No whole-grid HEX8 storage or float tolerance."""
import json
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import argparse
from hashlib import sha256

import prism
from verify_hex import verify
import contact

ROOT = Path(__file__).resolve().parent


def insist(test, message):
    if not test:
        raise ValueError(message)


def canonical(q):
    j = q.index(min(q))
    return q[j:] + q[:j]


def oriented(q):
    return canonical(tuple(q))


def run(data, pair_checks=True, index_checks=True):
    points, faces, _, o, _ = prism.coordinates(data)
    pairs, _ = prism.design(data)
    raw = [[points[j] for j in f] for f in faces]
    expected = Counter(oriented(f) for f in raw)
    volume = sum(prism.orient(f[0], f[j + 1], f[j], o) for f in raw for j in (1, 2)) / 6
    # Each step retains only unmatched boundary signatures and summary counts.
    pending = {}
    totals = Counter()
    maxsize = 0
    batches = []
    digest = sha256()
    boundary_points = set()
    local_interior_vertices = 0
    for bi, b in enumerate(prism.build(data)):
        insist(0 < b.count <= 220, "block budget")
        cells = b.materialize()
        insist(len(cells) == b.count, "incorrect block size")
        result = verify(cells)
        shell = result.pop("skin")
        outer = Counter(frozenset(q) for q in shell)
        insist(outer == Counter(frozenset(q) for q in b.boundary()), "block skin")
        stat = contact.audit(cells) if pair_checks else None
        if stat:
            insist(stat["face"] == result["interior_faces"], "local contact count")
            for k in ("pairs", "face", "edge", "vertex", "disjoint"):
                totals["local_" + k] += stat[k]
        if index_checks:
            for j in sorted({0, len(cells) // 2, len(cells) - 1}):
                insist(b.materialize(j) == cells[j], "inconsistent random access")
                totals["local_queries"] += 1
        vals = set()
        for f in shell:
            vals.update(f)
            q = oriented(f)
            k = frozenset(q)
            if k in pending:
                prev = pending.pop(k)
                insist(prev == oriented(f[::-1]), "two boundary loops have the same direction")
                totals["inter_block_pairs"] += 1
            else:
                pending[k] = q
        local_interior_vertices += result["vertices"] - len(vals)
        boundary_points.update(vals)
        maxsize = max(maxsize, len(cells))
        for cell in cells:
            digest.update((" ".join(str(c) for p in cell for c in p) + "\n").encode("ascii"))
        batches.append(
            dict(
                start=totals["cells"],
                kind=b.kind,
                count=len(cells),
                boundary=len(shell),
                volume=str(result["volume"]),
            )
        )
        for k in ("cells", "interior_faces", "plane_tests", "support_tests", "volume"):
            totals[k] += result[k]
        del cells, shell, outer, cell
    insist(Counter(pending.values()) == expected, "oriented prescribed boundary mismatch")
    insist(totals["volume"] == volume, "exact volume mismatch")
    totals["interior_faces"] += totals["inter_block_pairs"]
    insist(totals["cells"] * 6 == 2 * totals["interior_faces"] + len(raw), "incidence equation")
    totals["volume"] = str(volume)
    totals["vertices"] = local_interior_vertices + len(boundary_points)
    return dict(
        valid=True,
        matched_faces=pairs,
        kernel=list(map(str, o)),
        prescribed_faces=len(raw),
        oriented_boundary=True,
        blocks=len(batches),
        largest_block=maxsize,
        local_pair_checks=pair_checks,
        whole_grid_array=False,
        sha256_cells=digest.hexdigest(),
        **totals,
        block_list=batches
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("file", nargs="?", type=Path, default=ROOT / "best.json")
    p.add_argument("--incidence-only", action="store_true")
    p.add_argument("-o", type=Path)
    a = p.parse_args()
    data = json.loads(a.file.read_bytes())
    report = run(data, not a.incidence_only)
    if a.o:
        a.o.write_text(json.dumps(report, indent=2) + "\n", encoding="utf8")
    print(json.dumps({k: v for k, v in report.items() if k != "block_list"}, indent=2))
