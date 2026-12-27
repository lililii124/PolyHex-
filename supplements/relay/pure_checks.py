"""Audit pure triangle traces and schedule deductions without creating HEX8s.

Run alongside tiles.py, coarse.py and prism.py. This finite check uses a
reference tetrahedron before any displacement. The general argument uses
the affine invariance of each incident pair and applies in physical space.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations
import json

import coarse
import prism
import tiles


def run():
    pts = [tuple(map(Q, xyz)) for xyz in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    edges = list(combinations(range(4), 2))
    faces = list(combinations(range(4), 3))
    points = pts + [prism.avg([pts[u], pts[v]]) for u, v in edges]
    signatures = {}
    shells = compared = 0

    def relation(q, a, b):
        i = q.index(a)
        step = 1 if q[(i + 1) % 4] == b else -1
        key = tuple(q[(i + j * step) % 4] for j in range(4))
        prism.need(key[:2] == (a, b), "invalid common edge")
        if key not in signatures:
            signatures[key] = prism.base_weights(key)
        return signatures[key]

    for mask in range(1 << len(edges)):
        # Use the original edge index as the midpoint offset. Unmarked
        # midpoint entries in points are never referenced.
        marked = {edge: i for i, edge in enumerate(edges) if mask >> i & 1}
        pieces = [coarse.descendants(f, marked, 4) for f in faces]
        d = len(marked)
        prism.need(sum(map(len, pieces)) == 4 + 2 * d, "triangle count")
        for bits in range(1 << len(faces)):
            t = bits.bit_count()
            if t % 2:
                continue
            side = defaultdict(list)
            for i, children in enumerate(pieces):
                for k, piece in enumerate(children):
                    switch = k == 0 and bool(bits >> i & 1)
                    local = [points[j] for j in piece]
                    nodes, loops = tiles.split_three(local, switch)
                    for j, loop in enumerate(loops):
                        q = tuple(nodes[v] for v in loop)
                        # split_three lists the three corner quads first.
                        corner = switch and j < 3
                        for a, b in zip(q, q[1:] + q[:1]):
                            side[tuple(sorted((a, b)))].append((q, corner))

            m = 6 + 3 * d + 3 * t // 2
            prism.need(len(side) == 4 * m, "quadrangulation edge count")
            for (a, b), pair in side.items():
                prism.need(len(pair) == 2, "edge incidence")
                (q, x), (f, y) = pair
                if x or y:
                    continue
                prism.need(relation(q, a, b) == relation(f, a, b), "affine ratio")
                compared += 1

            forest = 1214 * m - 516
            unit = 328 * m + 3156 * t
            deduction = 607 * max(6 * d - 27, 0)
            prism.need(min(forest, unit) + deduction <= forest, "pure deduction")
            prism.need(607 * (18 + 6 * d) <= 607 * 45 + deduction, "average")
            shells += 1

    prism.need((shells, compared) == (512, 25208), "unexpected audit size")
    return dict(
        reference_shells=shells,
        checked_adjacencies=compared,
        distinct_oriented_quads=len(signatures),
        expanded_cells=0,
    )


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
