"""Check the seven printed tetrahedron lists with exact arithmetic.

Run with Python 3.9+ from any directory. Only paper/tables.tex and
paper/newtables.tex are read. No mesher, optimizer, or external data are used.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path


ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZa"
# Number listed and number of pairs sharing 0, 1, 2, or 3 vertices after coning.
EXPECTED = {
    "T0": (25, (320, 377, 213, 80)),
    "P0": (102, (11368, 3519, 1227, 357)),
    "T1": (26, (338, 394, 221, 82)),
    "P1": (81, (8585, 2976, 1004, 315)),
    "PA": (82, (8599, 3099, 1026, 317)),
    "TA": (25, (325, 373, 212, 80)),
    "TB": (25, (325, 373, 212, 80)),
}


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def read_table(source, name):
    start, end = "% BEGIN " + name, "% END " + name
    require(source.count(start) == source.count(end) == 1, name + " markers")
    block = source.split(start)[1].split(end)[0].split()
    require(block and block[0] == r"\begin{verbatim}" and block[-1] == r"\end{verbatim}",
            name + " verbatim environment")
    words = block[1:-1]
    require(len(words) == EXPECTED[name][0], name + " entry count")
    require(all(len(w) == 4 for w in words), name + " entry length")
    return [tuple(ALPHABET.index(c) for c in w) for w in words]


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


def passage_faces(name):
    return ((2, 0, 1), (3, 0, 1)) if name == "T1" else ((0, 1, 2), (0, 1, 3))


def pyramid_vertices(bit):
    square = [(-1, -1), (1, -1), (1, 1), (-1, 1)]
    v = [(72*x, 72*y, 0) for x, y in square] + [(0, 0, 72)]
    v += [(6*x, 6*y-12, 12) for x, y in square]
    rows = (
        [((6, -38, 46), (14, 7, 14, 21), 6624),
         ((24, -44, 16), (6, 17, 20, 9), Fraction(45216, 7)),
         ((-18, -30, -12), (29, 25, 15, 19), 3456)],
        [((-42, -66, 12), (29, 15, 35, 49), 1728),
         ((-27, -11, 43), (18, 40, 34, 12), Fraction(150624, 89)),
         ((66, -26, -14), (42, 34, 20, 28), 2304)],
    )
    denominator = (49, 89)[bit]
    for w, steps, delta in rows[bit]:
        a, b, _, d = v[-4:]
        end = tuple(x+y for x, y in zip(a, w))
        require(det(a, b, d, end) == delta > 0, ("turn determinant", bit, w))
        require(min(steps) > 0 and sum(steps[::2]) == sum(steps[1::2]), "step lengths")
        v += [tuple(x + Fraction(m*k, denominator) for x, k in zip(p, w))
              for p, m in zip(v[-4:], steps)]
    aperture = opening(v[0], v[1], v[4])
    require(v[-4:] == aperture[bit:] + aperture[:bit], ("pyramid exit", bit))
    return v


def lateral_triangles(x, y, m):
    triangles = []
    for z in (x, y):
        for e, w in [(0, 1), (2, 1), (2, 3), (0, 3)]:
            triangles += [(z+e, z+w, m+w), (z+e, m+w, m+e)]
    return triangles


def geometry(name):
    # Each ring is identified by the index of its first corner.
    if name.startswith("T"):
        v = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
        rim = [(0, 2, 3), (1, 2, 3)]
        for face in passage_faces(name):
            start = len(v)
            v += opening(*(v[i] for i in face))
            rim += frame(*face, *range(start, start+4))
        rings, multipliers, volume6 = [4, 8], [1], 1
    else:
        bit = int(name == "P1")
        v = pyramid_vertices(bit)
        # The list uses Y_i = d_(i+bit), but the frame needs d_0,...,d_3.
        aperture = [17 + (i-bit) % 4 for i in range(4)]
        rim = [(1, 2, 4), (2, 3, 4), (3, 0, 4)] + frame(0, 1, 4, *aperture)
        rings, multipliers, volume6 = [0, 5, 9, 13, 17], [12, 1, 1, 1], 8 * 72**3

    sides, pieces = [], []
    for x, y, mu in zip(rings, rings[1:], multipliers):
        m = len(v)
        v += [mean((1, mu), v[x+i], v[y+i]) for i in range(4)]
        triangles = lateral_triangles(x, y, m)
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
    return points, size, rim, sides, skin, cones, volume6 * scale**3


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
    points, size, rim, sides, skin, cones, target = geometry(name)
    require(all(i < size for tet in cells for i in tet), name + " vertex index")

    def volume(a, b, c, d):
        return det(points[a], points[b], points[c], points[d])

    for t in cells:
        require(volume(*t) > 0, (name, "table orientation", t))
    check_boundary(cells, rim + sides, volume)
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
    require(tuple(contacts[i] for i in range(4)) == EXPECTED[name][1],
            (name, "contact counts", contacts))
    print(name, len(cells), "listed,", len(full), "with cones,",
          sum(contacts.values()), "pairs by shared vertex count", dict(sorted(contacts.items())))
    check_colors(name, cells, sides, size)
    return cells


def classify(cells, colors):
    # The distance of the white count from two indexes the three columns.
    counts = Counter(abs(sum(int(colors[i]) for i in t) - 2) for t in cells)
    return tuple(counts[k] for k in range(3))


def ring_colors(mark, phase):
    return tuple(mark ^ phase ^ (i % 2) for i in range(4))


def labels(name, coarse, phase=0):
    """Append column labels and the fixed points in table order."""
    if name.startswith("T"):
        incoming, outgoing = passage_faces(name)
        a, b = coarse[incoming[0]], coarse[outgoing[0]]
        first = ring_colors(a, phase)
        second = ring_colors(b, phase ^ a ^ b)
        require(first == second, name + " moving mark")
        return coarse + first + second + (first[1],)*4
    bit = int(name == "P1")
    base = coarse[:4]
    d = ring_colors(coarse[0], bit)
    require(base == d[bit:] + d[:bit], name + " column colors")
    return coarse + base*4 + (base[1],)*16


def check_colors(name, cells, sides, size):
    # A moving mark or a shifted turn need not have a particular coarse coloring.
    # Include both choices of color names, and both phases for a passage.
    if name.startswith("T"):
        cases = product(product((0, 1), repeat=4), (0, 1))
    else:
        cases = [(ring_colors(a, 0) + (tip,), 0) for a, tip in product((0, 1), repeat=2)]
    profiles = Counter()
    for coarse, phase in cases:
        c = labels(name, coarse, phase)
        odd = c[-1]
        require(len(c) == size and all(sum(c[i] == odd for i in f) == 2 for f in sides),
                (name, "lateral labels", coarse, phase))
        flipped = labels(name, tuple(1-x for x in coarse), phase)
        require(flipped == tuple(1-x for x in c), name + " label reversal")
        profiles[classify(cells, c)] += 1
    print("  local label cases", sum(profiles.values()), "distinct profiles", len(profiles))


def check_cycle(cells, colors):
    # Consecutive zero edges must be opposite in a retained 2+2 tetrahedron.
    cycle = [(0, 4), (21, 24), (4, 5), (21, 25)]
    by_vertices = {frozenset(t): t for t in cells}
    codes = []
    for e, g in zip(cycle, cycle[1:] + cycle[:1]):
        i, j, k, l = e + g
        require(colors[i] == colors[j] != colors[k] == colors[l], ("PA colors", e, g))
        t = by_vertices.get(frozenset(e + g))
        require(t is not None, ("PA cycle", e, g))
        codes.append("".join(ALPHABET[i] for i in t))
    require(codes == ["04LO", "45LO", "54LP", "40LP"], ("PA cycle order", codes))
    print("PA four-cycle", *codes)


def pair_counts(tables, improved):
    p, left, right = ("PA", "TA", "TB") if improved else ("P0", "T0", "T0")
    pyramid_colors = labels(p, (0, 1, 0, 1, 0))
    pyramid = classify(tables[p], pyramid_colors)
    first = classify(tables[left], labels(left, (0, 0, 1, 0)))
    second = classify(tables[right], labels(right, (0, 0, 0, 1)))
    # The two remaining tetrahedra use vertices b, d, O, s, c in this order.
    ordinary = classify([(0, 1, 2, 3), (1, 4, 2, 3)], (1, 0, 0, 0, 1))
    total = tuple(map(sum, zip(pyramid, pyramid, first, second, ordinary)))
    print("Counts (2+2, 3+1, 4+0)", p, pyramid, left, first, right, second,
          "two ordinary", ordinary, "total", total)
    if improved:
        require(pyramid == (56, 26, 0) and first == second == (22, 3, 0)
                and total == (156, 60, 0), "revised classification")
        check_cycle(tables[p], pyramid_colors)
    else:
        require(pyramid == (29, 60, 13) and first == second == (20, 5, 0)
                and total == (98, 132, 26), "original classification")
    a, b, c = total
    for factor in ((1,) if improved else (8, 1)):
        terminal = factor*a + 3*b + 9*c
        pair = 332*10 + 86*terminal
        target = 161080 if improved else (624620 if factor == 8 else 329640)
        require(5*pair == target, ("five-pair count", 5*pair, target))
        print(terminal, "terminal tetrahedra per pair,", pair, "hexes per pair,",
              5*pair, "for five pairs,", pair//2, "per boundary face")


def main():
    paper = Path(__file__).resolve().parents[1] / "paper"
    original = (paper / "tables.tex").read_text(encoding="utf-8")
    revised = (paper / "newtables.tex").read_text(encoding="utf-8")
    tables = {name: verify(original if name in ("T0", "P0") else revised, name)
              for name in EXPECTED}
    pair_counts(tables, improved=False)
    pair_counts(tables, improved=True)
    tetra = 332 + max(len(tables[k]) for k in ("T0","T1"))*9*86
    pyramid = 4*332 + max(len(tables[k]) for k in ("P0","P1"))*9*86
    require((32*tetra+pyramid,pyramid)==(734868,80276), "general bound")
    print("General upper bound with the four lists:",32*tetra+pyramid,"* T +",pyramid)


if __name__ == "__main__":
    main()
