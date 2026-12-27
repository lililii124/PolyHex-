"""Independent rational checks for the triangular opening in PolyHex §4.

Run Python 3.11 from any directory. The script reads the coefficients,
incidences and line certificates in the accompanying Lean sources. The
sample weights are a regression test. The Lean theorems apply to general
positive weights and are checked separately by formal/audit.py.
"""
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import re

src = Path(__file__).resolve().parent / "formal"


def test(hyp, explanation):
    if not hyp:
        raise ValueError(explanation)


def section(path, keyword):
    return (src / path).read_text(encoding="utf8").split(keyword, 1)[1].split("\n\n", 1)[0]


def load():
    s = section("Aperture.lean", "def coeff ")
    weights = [Q(v) for v in re.findall(r"\d+/\d+", s)]
    pts = [tuple(Q(i == j) for j in range(3)) for i in range(3)]
    test(len(weights) == 12, "coefficient count")
    pts.extend(tuple(weights[i:i + 3]) for i in range(0, 12, 3))
    for p in pts[3:]:
        test(min(p) > 0 and sum(p) == 1, "barycentric coordinates")
    s = section("Aperture.lean", "def table ")
    ids = [int(i) + (3 if side == "r" else 0) for side, i in
           re.findall(r"\.in([lr]) (\d)", s)]
    test(len(ids) == 21, "triangle corner count")
    tiles = [tuple(ids[i:i + 3]) for i in range(0, 21, 3)] + [(3, 4, 5, 6)]
    s = section("ApertureFaces.lean", "private def lines ")
    lines = [tuple(map(int, line)) for line in
             re.findall(r"\((-?\d+),(-?\d+),(-?\d+)\)", s)]
    test(len(lines) == 64, "certificate matrix dimensions")
    return pts, tiles, lines


def edges(t):
    return zip(t, t[1:] + t[:1])


def area(t, pts):
    return sum(pts[i][1]*pts[j][2] - pts[i][2]*pts[j][1] for i, j in edges(t))


def turn(x, y, z):
    return (y[1]-x[1])*(z[2]-x[2]) - (y[2]-x[2])*(z[1]-x[1])


def projected(pts, w):
    result = []
    for p in pts:
        q = [a*b for a, b in zip(p, w)]
        result.append(tuple(a/sum(q) for a in q))
    return result


def as_sets(pts, tiles):
    return {frozenset(pts[i] for i in t) for t in tiles}


def run():
    pts, tiles, lines = load()
    ratios = [area(t, pts) for t in tiles]
    expected = list(map(Q, ("1/4", "2/9", "1/4", "5/108", "5/108", "2/27", "2/27", "1/27")))
    test(ratios == expected, "reference area mismatch")
    oriented = [e for t in tiles for e in edges(t)]
    test(len(oriented) == len(set(oriented)), "duplicate oriented edge")
    rim = {e for e in oriented if e[::-1] not in oriented}
    test(rim == {(0, 1), (1, 2), (2, 0)}, "boundary edge mismatch")
    for i, j in combinations(range(8), 2):
        for a, b in ((i, j), (j, i)):
            u, v, c = lines[8*a + b]
            vals = [36*(u*p[1] + v*p[2])-c for p in pts]
            test(max(vals[k] for k in tiles[a]) <= 0 <= min(vals[k] for k in tiles[b]),
                 "separator direction")
            zeros = {k for k in tiles[a] if vals[k] == 0}
            test(zeros == set(tiles[a]).intersection(tiles[b]), "shared face mismatch")
            test(len(zeros) < len(tiles[a]), "improper face")
    perms = (0, 2, 1)
    cases = 0
    for w in product(range(1, 6), repeat=3):
        p = projected(pts, w)
        for t in tiles:
            test(all(turn(p[t[i-2]], p[t[i-1]], p[t[i]]) > 0 for i in range(len(t))),
                 "nonpositive turn")
        test(sum(area(t, p) for t in tiles) == 1, "area mismatch after projection")
        both = as_sets(p, tiles)
        test(len(both) == 8, "repeated tile")
        flipped = [tuple(x[i] for i in perms) for x in pts]
        for alt in (pts, flipped):
            test(as_sets(projected(alt, w), tiles) == both, "alignment mismatch")
            wrong = (w[0], 2*w[1], w[2])
            test(not as_sets(projected(alt, wrong), tiles).intersection(both),
                 "unexpected agreement after perturbation")
            cases += 2
    return dict(area_ratios=[str(x) for x in ratios], outer_edges=len(rim),
                interior_edges=(len(oriented)-len(rim))//2, unordered_pairs=28,
                directed_certificates=56, weight_triples=125, comparisons=cases, passed=True)


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
