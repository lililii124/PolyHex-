"""Check the two printed tables with exact arithmetic. Run with Python 3.9+."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def read_table(source, name):
    start, end = "% BEGIN " + name, "% END " + name
    require(source.count(start) == source.count(end) == 1, name + " markers")
    block = source.split(start)[1].split(end)[0].split()
    require(block and block[0] == r"\begin{verbatim}" and block[-1] == r"\end{verbatim}",
            name + " verbatim environment")
    alphabet = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZa"
    words = block[1:-1]
    require(len(words) == {"T0": 25, "P0": 102}[name], name + " entry count")
    require(all(len(w) == 4 for w in words), name + " entry length")
    return [tuple(alphabet.index(c) for c in w) for w in words]


def mean(weights, *points):
    return tuple(Fraction(sum(w*x for w, x in zip(weights, axis)), sum(weights))
                 for axis in zip(*points))


def opening(a, b, c):
    o = mean((1, 1, 1), a, b, c)
    return [mean((5, 1), o, a), mean((12, 1, -1), o, b, c),
            mean((7, -1), o, a), mean((12, 1, -1), o, c, b)]


def frame(a, b, c, p, q, r, s):
    return [(a, b, q), (b, c, r), (c, a, s), (a, q, p),
            (a, p, s), (b, r, q), (c, s, r)]


def cap(i):
    return [(i, i+1, i+2), (i, i+2, i+3)]


def geometry(name):
    # Each ring is identified by the index of its first corner.
    if name == "T0":
        v = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
        v += opening(v[0], v[1], v[2]) + opening(v[0], v[1], v[3])
        rim = [(0, 2, 3), (1, 2, 3)] + frame(0, 1, 2, 4, 5, 6, 7)
        rim += frame(0, 1, 3, 8, 9, 10, 11)
        rings, multipliers, volume6 = [4, 8], [1], 1
    else:
        square = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
        v = [(72*x, 72*y, 0) for x, y in square] + [(0, 0, 72)]
        v += [(6*x, 6*y-12, 12) for x, y in square]
        for w, steps in [((6, -38, 46), (14, 7, 14, 21)),
                         ((24, -44, 16), (6, 17, 20, 9)),
                         ((-18, -30, -12), (29, 25, 15, 19))]:
            v += [tuple(x + Fraction(m*d, 49) for x, d in zip(p, w))
                  for p, m in zip(v[-4:], steps)]
        require(v[-4:] == opening(v[0], v[1], v[4]), "P0 exit")
        rim = [(1, 2, 4), (2, 3, 4), (3, 0, 4)] + frame(0, 1, 4, 17, 18, 19, 20)
        rings, multipliers, volume6 = [0, 5, 9, 13, 17], [12, 1, 1, 1], 8 * 72**3

    sides, pieces = [], []
    for x, y, mu in zip(rings, rings[1:], multipliers):
        m = len(v)
        v += [mean((1, mu), v[x+i], v[y+i]) for i in range(4)]
        triangles = []
        for z in (x, y):
            for e, w in [(0, 1), (2, 1), (2, 3), (0, 3)]:
                triangles += [(z+e, z+w, m+w), (z+e, m+w, m+e)]
        sides += triangles
        pieces.append((v[x:x+4] + v[y:y+4], triangles + cap(x) + cap(y)))

    size = len(v)
    cones = []
    for corners, triangles in pieces:
        # Each face plane contains four corners and supports the whole frustum.
        for i, j, k in triangles:
            d = [det(v[i], v[j], v[k], p) for p in corners]
            require(d.count(0) == 4 and (min(d) == 0 or max(d) == 0),
                    ("frustum face", i, j, k))
            cones.append((len(v), i, j, k))
        v.append(mean([1]*8, *corners))
    scale = lcm(*(x.denominator for p in v for x in p))
    points = [tuple(int(x*scale) for x in p) for p in v]
    require(len(set(points)) == len(points), name + " repeated point")
    skin = rim + cap(rings[0]) + cap(rings[-1])
    return points, size, rim + sides, skin, cones, volume6 * scale**3


def det(a, b, c, d):
    x, y, z = (p-q for p, q in zip(b, a))
    u, v, w = (p-q for p, q in zip(c, a))
    r, s, t = (p-q for p, q in zip(d, a))
    return x*(v*t-w*s) + y*(w*r-u*t) + z*(u*s-v*r)


def check_boundary(cells, expected, volume):
    incident = defaultdict(list)
    for tet in cells:
        for i, p in enumerate(tet):
            face = tuple(sorted(tet[:i] + tet[i+1:]))
            incident[face].append(volume(*face, p))
    boundary = []
    for face, values in incident.items():
        if len(values) == 1:
            boundary.append(face)
        else:
            require(len(values) == 2 and values[0]*values[1] < 0,
                    ("internal face", face))
    require(Counter(boundary) == Counter(tuple(sorted(f)) for f in expected),
            "boundary mismatch")


def clip_edges(tet, other, forms):
    # Clip each closed edge against the four inward half-spaces of other.
    for i, j in combinations(tet, 2):
        lo, hi = 0, 1
        for f in forms:
            a, b = f[i], f[j]
            if a < 0 and b < 0:
                lo, hi = 1, 0
                break
            if a < 0:
                lo = max(lo, Fraction(a, a-b))
            if b < 0:
                hi = min(hi, Fraction(a, a-b))
        common = [t for t, p in enumerate((i, j)) if p in other]
        ok = (lo, hi) == (common[0], common[-1]) if common else lo > hi
        require(ok, ("edge intersection", i, j, other, lo, hi))


def verify(source, name):
    cells = read_table(source, name)
    points, size, sides, skin, cones, target = geometry(name)
    require(all(i < size for tet in cells for i in tet), name + " vertex index")

    def volume(a, b, c, d):
        return det(points[a], points[b], points[c], points[d])

    for t in cells:
        require(volume(*t) > 0, (name, "table orientation", t))
    check_boundary(cells, sides, volume)
    full = cells.copy()
    for o, a, b, c in cones:
        full.append((o, a, b, c) if volume(o, a, b, c) > 0 else (o, a, c, b))
    volumes = [volume(*t) for t in full]
    require(min(volumes) > 0 and sum(volumes) == target, name + " volume")
    check_boundary(full, skin, volume)
    for face in skin:
        values = [volume(*face, i) for i in range(len(points))]
        require(min(values) == 0 or max(values) == 0, ("outside", face))

    # Positive orientation makes these the unnormalized barycentric coordinates.
    forms = {t: [[volume(*t[:k], i, *t[k+1:]) for i in range(len(points))]
                 for k in range(4)] for t in full}
    # Every extreme point has three independent active planes, hence two
    # from the same tetrahedron. It therefore lies on one of the twelve edges.
    contacts = Counter()
    for a, b in combinations(full, 2):
        clip_edges(a, b, forms[b])
        clip_edges(b, a, forms[a])
        contacts[len(set(a) & set(b))] += 1
    print(name, len(cells), "listed,", len(full), "with cones,",
          sum(contacts.values()), "pairs by shared vertex count", dict(sorted(contacts.items())))
    return cells


def classify(cells, colors):
    # The distance of the white count from two indexes the three columns.
    counts = Counter(abs(sum(int(colors[i]) for i in t) - 2) for t in cells)
    return tuple(counts[k] for k in range(3))


def main():
    source = (Path(__file__).resolve().parents[1] / "paper/tables.tex").read_text(encoding="utf-8")
    t, p = verify(source, "T0"), verify(source, "P0")
    # Coarse vertices, then alternating rings, then white fixed points.
    pyramid = classify(p, "01010" + "0101"*4 + "1111"*4)
    through = [classify(t, s + "0101"*2 + "1111") for s in ("0010", "0001")]
    # The two remaining tetrahedra use the vertices b, d, O, s, c in this order.
    ordinary = classify([(0, 1, 2, 3), (1, 4, 2, 3)], "10001")
    total = tuple(map(sum, zip(pyramid, pyramid, *through, ordinary)))
    print("Counts (2+2, 3+1, 4+0) per P0, per T0, two ordinary, total")
    print(pyramid, *through, ordinary, total)
    require(pyramid == (29, 60, 13) and through == [(20, 5, 0)]*2
            and total == (98, 132, 26), "classification mismatch")
    a, b, c = total
    for factor in (8, 1):
        pair = 332*10 + 86*(factor*a + 3*b + 9*c)
        print(pair, "hexes per pair,", 5*pair, "for five pairs")


if __name__ == "__main__":
    main()
