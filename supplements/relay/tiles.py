"""Rational triangle templates from PolyHex-Blocks, with a standalone audit."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations

SIX = [(0, 1, 2, 4), (0, 4, 5, 8), (4, 2, 6, 5), (2, 3, 7, 6), (3, 0, 8, 7), (5, 6, 7, 8)]


def need(condition, msg):
    if not condition:
        raise ValueError(msg)


def vec(a, b):
    return tuple(y - x for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y * w - z * v, z * u - x * w, x * v - y * u)


def mean(*points):
    return tuple(sum(xs) / F(len(points)) for xs in zip(*points))


def translate(o, *directions):
    return tuple(x + sum(c * v[i] for c, v in directions) for i, x in enumerate(o))


def cycle(s):
    return zip(s, s[1:] + s[:1])


def ring(L, R, D, p):
    o = mean(L, R)
    x, y = vec(o, R), vec(o, D)
    a, b, c, d = F(1, 3), F(1, 6), F(5, 12), F(2, 3)
    return [translate(o, (h, y), (k, x)) for h, k in [(p, 0), (a, 0), (c, b), (d, 0), (c, -b)]]


def split_six(v):
    L, _, R, D = v
    return v + ring(L, R, D, F(1, 6)), SIX


def split_five(v):
    L, M, R, D = v
    need(mean(L, R) == M, "T1 requires a midpoint")
    # Collapse the first tile of SIX by putting its tip on LR and omit it.
    w = [0, 1, 2, 3, 1, 4, 5, 6, 7]
    return v + ring(L, R, D, 0)[1:], [tuple(w[i] for i in q) for q in SIX[1:]]


def split_three(v, even):
    m = [mean(x, y) for x, y in cycle(v)]
    o = mean(*v)
    pts = v + m + [o]
    if even:
        pts.extend(mean(o, mean(m[i], m[i - 1])) for i in range(3))
    q = [(i, 3 + i, 7 + i if even else 6, 3 + (i - 1) % 3) for i in range(3)]
    if even:
        q.extend((3 + i, 7 + (i + 1) % 3, 6, 7 + i) for i in range(3))
    return pts, q


def certify(pts, quads, rim):
    """Verify a planar patch, including all segment contacts, with exact arithmetic."""
    need(len(set(pts)) == len(pts), "coincident vertices")
    need(set(range(len(pts))) == set().union(*map(set, quads)), "unused vertex")

    def edge(i, j):
        return vec(pts[i], pts[j])

    def area(q):
        return tuple(sum(t) for t in zip(*(cross(pts[i], pts[j]) for i, j in cycle(q))))

    n = area(rim)
    total = dot(n, n)
    need(total > 0 and all(dot(n, edge(0, i)) == 0 for i in range(len(pts))), "bad plane")

    def turn(i, j, k):
        return dot(n, cross(edge(i, j), edge(i, k)))

    need(all(turn(i, j, k) >= 0 for i, j in cycle(rim) for k in range(len(pts))), "outside rim")
    directed = Counter()
    margin = F(1)
    for q in quads:
        need(len(q) == len(set(q)) == 4, "quad expected")
        for t, j in enumerate(q):
            i, k = q[t - 1], q[(t + 1) % 4]
            need(turn(i, j, k) > 0, "nonconvex face")
            u, v = edge(j, i), edge(j, k)
            z = cross(u, v)
            margin = min(margin, dot(z, z) / (dot(u, u) * dot(v, v)))
            directed[i, j] += 1
    need(sum(dot(n, area(q)) for q in quads) == total, "oriented area mismatch")
    need(all(c == 1 for c in directed.values()), "duplicate directed edge")
    need({(i, j) for i, j in directed if (j, i) not in directed} == set(cycle(rim)), "changed rim")
    edges = sorted({tuple(sorted(e)) for e in directed})
    for i, j in edges:
        for k in range(len(pts)):
            if k not in (i, j):
                need(turn(i, j, k) != 0 or dot(edge(k, i), edge(k, j)) > 0, "hanging point")
    for (i, j), (k, l) in combinations(edges, 2):
        if len({i, j, k, l}) == 4:
            need(
                turn(i, j, k) * turn(i, j, l) >= 0 or turn(k, l, i) * turn(k, l, j) >= 0, "crossing"
            )
    for q, r in combinations(quads, 2):
        both = set(q) & set(r)
        if len(both) > 1:
            need(
                len(both) == 2 and all(any(set(e) == both for e in cycle(s)) for s in [q, r]),
                "nonfacial contact",
            )
    return margin


def tile(v, three, even):
    if three:
        pts, q = split_three(v, even)
    else:
        a, b, c = v
        ring = [a, mean(a, b), b, c]
        pts, q = split_six(ring[1:] + ring[:1]) if even else split_five(ring)
    return [tuple(pts[j] for j in f) for f in q]


def audit():
    t = [(0, 0, 0), (1, 0, 0), (0, 1, 0)]
    for three in [False, True]:
        for even in [False, True]:
            quads = tile(t, three, even)
            rim = [t[0], mean(t[0], t[1]), t[1]]
            if three:
                rim.append(mean(t[1], t[2]))
            rim.append(t[2])
            if three:
                rim.append(mean(t[2], t[0]))
            pts = list(dict.fromkeys(rim + [x for q in quads for x in q]))
            certify(pts, [tuple(pts.index(x) for x in q) for q in quads], list(range(len(rim))))
            need(len(quads) == (6 if even else 3 if three else 5), "wrong tile count")
    return True


if __name__ == "__main__":
    print(audit())
