"""Exact pairwise closed-cell checks for small convex VTK HEX8 meshes.

Each input cell must already have passed a convexity and facet check.
All projections below use integer arithmetic with local denominators.

The candidate axes include every facet normal of A-B. A facet of that
Minkowski difference is supported by a facet of A or B, or by two
nonparallel edges. A strict separating axis certifies an empty contact.
At every weak separation, common points must belong to both supporting
faces. Intersecting their vertex sets therefore bounds the common points.

For completeness, suppose A and B meet exactly in a common face F
(possibly an edge or vertex). For any surviving vertices a,b on the two
sides, a-b lies in the minimal face of A-B containing 0. As 0 is in its
relative interior, -r(a-b) = u-v for some r>0, u in A and v in B. Then
(ra+u)/(1+r) = (rb+v)/(1+r) lies in F, forcing a,b in F by the face
property. Thus the test detects all conforming contacts.
"""

from fractions import Fraction
from itertools import combinations
from math import gcd, lcm


_FACES = ((0, 1, 2, 3), (4, 5, 6, 7), (0, 1, 5, 4), (1, 2, 6, 5), (2, 3, 7, 6), (3, 0, 4, 7))
_EDGES = (
    (0, 1),
    (1, 2),
    (2, 3),
    (3, 0),
    (4, 5),
    (5, 6),
    (6, 7),
    (7, 4),
    (0, 4),
    (1, 5),
    (2, 6),
    (3, 7),
)
_KINDS = {0: "disjoint", 1: "vertex", 2: "edge", 4: "face"}


def _sub(a, b):
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def _cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def _primitive(axis):
    x, y, z = axis
    if not (x or y or z):
        return None
    d = gcd(x, y, z)
    if (x or y or z) < 0:
        d = -d
    return x // d, y // d, z // d


class _Cell:
    def __init__(self, cell, ids):
        points = [tuple(p) for p in cell]
        if len(points) != 8 or any(len(p) != 3 for p in points):
            raise ValueError("expected eight triples per cell")
        if any(type(x) not in (int, Fraction) for p in points for x in p):
            raise ValueError("expected integer or Fraction coordinates")
        self.ids = tuple(ids.setdefault(p, len(ids)) for p in points)
        self.vertices = frozenset(self.ids)
        if len(self.vertices) != 8:
            raise ValueError("repeated HEX8 vertex")
        self.contacts = {frozenset(self.ids[i] for i in group) for group in _EDGES + _FACES}
        d = self.denominator = lcm(*(x.denominator for p in points for x in p))
        vs = self.points = tuple(
            tuple(x.numerator * (d // x.denominator) for x in p) for p in points
        )
        self.box = tuple((min(line), max(line)) for line in zip(*vs))
        self.directions = set(_primitive(_sub(vs[i], vs[j])) for i, j in _EDGES)
        self.normals = set(
            _primitive(_cross(_sub(vs[j], vs[i]), _sub(vs[k], vs[i]))) for i, j, k, _ in _FACES
        )
        if None in self.normals:
            raise ValueError("degenerate HEX8 facet")


def _axes(a, b):
    seen = a.normals | b.normals
    yield from seen
    for u in a.directions:
        for v in b.directions:
            axis = _primitive(_cross(u, v))
            if axis is not None and axis not in seen:
                seen.add(axis)
                yield axis


def _scaled(points, factor):
    if factor == 1:
        return points
    return [(x * factor, y * factor, z * factor) for x, y, z in points]


def _check(a, b, stats):
    """Prove the exact shared face or strict disjointness of a pair."""
    da, db = a.denominator, b.denominator
    for (lo, hi), (left, right) in zip(a.box, b.box):
        if hi * db < left * da or right * da < lo * db:
            stats["bbox_gaps"] += 1
            return "disjoint"

    common = a.vertices & b.vertices
    n = len(common)
    if n > 1 and (common not in a.contacts or common not in b.contacts):
        raise ValueError(f"{n} shared vertices do not form one full edge or facet in both cells")

    d = gcd(da, db)
    va, vb = _scaled(a.points, db // d), _scaled(b.points, da // d)
    alive_a, alive_b = set(a.vertices), set(b.vertices)
    for x, y, z in _axes(a, b):
        stats["axes_checked"] += 1
        pa = [x * i + y * j + z * k for i, j, k in va]
        pb = [x * i + y * j + z * k for i, j, k in vb]
        low_a, high_a = min(pa), max(pa)
        low_b, high_b = min(pb), max(pb)
        if high_a < low_b or high_b < low_a:
            return "disjoint"
        if not common or (high_a != low_b and high_b != low_a):
            continue
        level = high_a if high_a == low_b else high_b
        alive_a.intersection_update(i for i, t in zip(a.ids, pa) if t == level)
        alive_b.intersection_update(i for i, t in zip(b.ids, pb) if t == level)
        # The common convex hull is contained in both cells. An upper
        # bound equal to this hull on either side already proves equality.
        if alive_a == common or alive_b == common:
            return _KINDS[n]
    raise ValueError(f"intersection exceeds the convex hull of {n} shared vertices")


def audit(cells):
    """Audit every unordered pair, raising ValueError on invalid contact.

    Takes at most 600 individually verified convex HEX8s in VTK order.
    Returns a JSON-compatible dictionary of contact and check counts.
    """
    ids, blocks = {}, []
    for i, cell in enumerate(cells):
        if i >= 600:
            raise ValueError("pairwise audit is restricted to at most 600 cells")
        blocks.append(_Cell(cell, ids))
    n = len(blocks)
    stats = dict(
        valid=True,
        cells=n,
        pairs=n * (n - 1) // 2,
        disjoint=0,
        vertex=0,
        edge=0,
        face=0,
        bbox_gaps=0,
        axes_checked=0,
    )
    for i, j in combinations(range(n), 2):
        try:
            category = _check(blocks[i], blocks[j], stats)
        except ValueError as exc:
            raise ValueError(f"cells {i} and {j}: {exc}") from exc
        stats[category] += 1
    return stats


if __name__ == "__main__":
    import unittest
    from itertools import product

    def cube(x=0, y=0, z=0, size=1):
        return tuple(
            (x + i * size, y + j * size, z + k * size)
            for k in (0, 1)
            for i, j in ((0, 0), (1, 0), (1, 1), (0, 1))
        )

    class ContactTests(unittest.TestCase):
        def test_shared(self):
            grid = [cube(*origin) for origin in product(range(2), repeat=3)]

            def skew(x, y, z):
                d = 10 + x + 2 * y + 3 * z
                return tuple(Fraction(u, d) for u in (x + y, y + z, z + x))

            for cells in (grid, [[skew(*p) for p in cell] for cell in grid]):
                r = audit(cells)
                self.assertEqual((r["pairs"], r["vertex"], r["edge"], r["face"]), (28, 4, 12, 12))

        def test_tiny_gap_and_overlap(self):
            d = Fraction(1, 10**40)
            self.assertEqual(audit([cube(), cube(1 + d)])["disjoint"], 1)
            with self.assertRaises(ValueError):
                audit([cube(), cube(1 - d)])

        def test_invalid(self):
            h = Fraction(1, 2)
            for bad in (
                cube(),
                cube(1, h),
                cube(1, size=h),
                cube(1, 1, size=h),
                cube(h, h, h, h / 2),
            ):
                with self.assertRaises(ValueError):
                    audit([cube(), bad])

        def test_skew_edges(self):
            bar = [(6 * x, y, z) for x, y, z in cube(-1, -1, -1, 2)]

            def crossing(h):
                return [
                    (x + z, h + x + 4 * y - z, -h - x + 4 * y + z)
                    for x, y, z in cube(-1, -1, -1, 2)
                ]

            self.assertEqual(audit([bar, crossing(4)])["disjoint"], 1)
            with self.assertRaises(ValueError):
                audit([bar, crossing(3)])

    unittest.main()
