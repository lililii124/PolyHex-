from fractions import Fraction as F
import json
from pathlib import Path
from itertools import product

from saddle import *
from verify_hex import verify
from contact import audit


def surface(pts, weights, ij, uv):
    i, j, u, v = pts
    wi, wj, wu, wv, hu, hv, hi, hj = weights
    expected = []
    for a, b, c, w, t, s, short in (
        (u, i, j, hu, wi, wj, ij),
        (v, i, j, hv, wi, wj, ij),
        (i, u, v, hi, wu, wv, uv),
        (j, u, v, hj, wu, wv, uv),
    ):
        expected.extend(
            tuple(v.p for v in q)
            for q in prism.mixed(*map(prism.stationary, (a, b, c)), F(w), F(t), F(s), short)
        )
    return expected


def test(pts, weights, ij=True, uv=True):
    blocks = list(saddle(*pts, *weights, ij, uv))
    cells = [c for b in blocks for c in b.materialize()]
    full = verify(cells, surface(pts, weights, ij, uv), abs(prism.orient(*pts)) / 6)
    checks = audit(cells)
    total = 0
    for b in blocks:
        for k in range(b.count):
            prism.need(cells[k + total] == b.materialize(k), "random access")
        total += b.count
    prime = [verify([cell])["volume"] for cell in cells]
    prism.need(min(prime) > 0 and sum(prime) == full["volume"], "volume")
    return dict(
        ijk=weights,
        points=pts,
        shortA=ij,
        shortB=uv,
        counts=[b.count for b in blocks],
        min_volume=min(prime),
        **full,
        all_pairs=checks["pairs"]
    )


def side_planes():
    planes = []
    anchor = (F(0), F(0), F(0))
    top = F(0), F(0), F(1)
    for q in SECTOR:
        a, b, c, d = q
        normal = prism.cross(prism.sub(b, a), prism.sub(c, a))
        need = prism.need
        need(prism.dot(normal, prism.sub(d, a)) == 0, "planarity")
        f = tuple(v / normal[2] for v in normal)
        z = prism.dot(f, a)
        turns = [
            -prism.cross(prism.sub(q[j], q[j - 1]), prism.sub(q[(j + 1) % 4], q[j]))[2]
            for j in range(4)
        ]
        need(min(turns) > 0, "strict projected convexity")
        need(all(abs(x) <= 1 - z0 and abs(y) <= z0 for x, y, z0 in q), "outside tetrahedron")
        lo = z - F(1, 8) - 3 * abs(f[1]) / 128
        hi = F(15, 16) - z - 3 * abs(f[0]) / 128
        need(lo > 0 and hi > 0, "bad pole")
        planes.append(dict(f=f, t=z, turns=turns, pole_slacks=[lo, hi]))
    return planes


if __name__ == "__main__":
    std = (I, J, U, V)
    tests = [test(std, (1,) * 8)]
    tests.extend(
        test(std, (1, 7, 5, 2, 11, 3, 17, 1), a, b) for a, b in product([True, False], repeat=2)
    )
    tests.append(
        test(
            (v8(0, 1, -2), v8(3, 2, 7), v8(8, 10, 5), v8(5, -1, 9)),
            (F(1, 64), 85, 6, F(5, 14), F(1, 10000), F(1, 3), F(2, 5), F(200)),
        )
    )
    report = dict(support=side_planes(), tests=tests)
    print(json.dumps(report, default=str, indent=2))
