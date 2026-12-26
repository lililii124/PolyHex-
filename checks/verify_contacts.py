"""Exact checks on the four reference passages and turns, without coning.

Run python -B checks/verify_contacts.py. Only the standard library,
verify_tables and the two printed list files are needed. All geometric
tests below discard the temporary cap diagonals and cone vertices.
"""

from collections import Counter, defaultdict, namedtuple
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import verify_tables as vt


Region = namedtuple("Region", "vertices edges inequalities")


def cycle(face):
    return [(face[i-1], face[i]) for i in range(len(face))]


def region(points, loops):
    """Store each inward half-space by its values on all indexed points."""
    ids = frozenset(i for face in loops for i in face)
    edges = {tuple(sorted(edge)) for face in loops for edge in cycle(face)}
    forms = []

    def plane(a, b, c):
        return [vt.det(points[a], points[b], points[c], p) for p in points]

    if len(loops) == 1:
        # A triangle is a plane equality cut by the three walls of a cone
        # from any point outside that plane. This also works for coplanar pairs.
        normal = plane(*loops[0])
        apex = next(i for i, h in enumerate(normal) if h)
        forms.extend((normal, [-h for h in normal]))
        loops = [(a, b, apex) for a, b in edges]
    for face in loops:
        values = plane(*face[:3])
        if min(values[i] for i in ids) < 0:
            values = [-h for h in values]
        assert all(values[i] == 0 if i in face else values[i] > 0 for i in ids)
        forms.append(values)
    return Region(ids, edges, forms)


def intersection(a, b, points, index):
    """Return the contact vertices, rejecting any new unindexed point.

    Three independent active planes at an extreme point include two
    from one region. Their intersection with that region is an edge or
    vertex. Thus clipping edges in both directions suffices in all dimensions.
    """
    result = set()
    for source, target in ((a, b), (b, a)):
        for i, j in source.edges:
            low, high = 0, 1
            for h in target.inequalities:
                u, v = h[i], h[j]
                if u < 0 and v < 0:
                    break
                if u < 0:
                    low = max(low, Q(-u, v-u))
                if v < 0:
                    high = min(high, Q(u, u-v))
                if low > high:
                    break
            else:
                for t in {low, high}:
                    p = tuple(x + t*(y-x) for x, y in zip(points[i], points[j]))
                    assert p in index, (a.vertices, b.vertices, p)
                    result.add(index[p])
    return result


def check_links(triangles, n):
    for v in range(n):
        graph = defaultdict(list)
        for face in triangles:
            if v in face:
                a, b = set(face) - {v}
                graph[a].append(b)
                graph[b].append(a)
        assert len(graph) >= 3 and all(len(x) == len(set(x)) == 2 for x in graph.values())
        start = next(iter(graph))
        seen = {start}
        prev, cur = start, graph[start][0]
        while cur != start:
            assert cur not in seen
            seen.add(cur)
            nxt, = set(graph[cur]) - {prev}
            prev, cur = cur, nxt
        assert seen == set(graph)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def cap_form(rows):
    # Signed maximal minors annihilate the three homogeneous cap rows.
    return tuple((-1)**i * vt.det((0, 0, 0), *(v[:i] + v[i+1:] for v in rows))
                 for i in range(4))


def normalize(p):
    assert p[-1] > 0
    return tuple(Q(x, p[-1]) for x in p)


def template(triangle, weighted):
    # Barycentric numerators over 20 for one half. Interchanging the last
    # two columns gives the other half. The first corner is the singleton.
    nodes = [(20, 0, 0), (0, 20, 0), (0, 10, 10), (10, 5, 5),
             (12, 6, 2), (4, 14, 2), (4, 10, 6), (10, 6, 4)]
    tiles = [(4, 5, 6, 7)] + [(i, j, j+4, i+4) for i, j in cycle(range(4))]
    s, i, j = triangle
    for order in ((s, i, j), (s, j, i)):
        axes = list(zip(*(weighted[k] for k in order)))
        verts = [normalize(tuple(dot(b, axis) for axis in axes)) for b in nodes]
        for tile in tiles:
            yield tuple(verts[k] for k in tile)


def check_images(points, x, y, fixed, mu, sides):
    """Change the homogeneous denominator, then build J from the cap planes."""
    scale = 16 * max(abs(t) for p in points for t in p)
    lifts = [tuple(scale*t for t in p) + (scale + dot(p, (1, 2, 4)),) for p in points]
    center = tuple(mu*b-a for a, b in zip(lifts[x[0]], lifts[y[0]]))
    forms = [cap_form([lifts[k] for k in cap[:3]]) for cap in (x, y)]
    assert all(dot(form, center) for form in forms)
    coeff = [sum(Q(form[j], dot(form, center)) for form in forms) for j in range(4)]
    assert dot(coeff, center) == 2

    def reflect(v):
        t = dot(coeff, v)
        return tuple(a-t*c for a, c in zip(v, center))

    weighted = {k: normalize(lifts[k]) for k in x + fixed}
    for i, j, m in zip(x, y, fixed):
        factor = Q(mu * lifts[j][-1], lifts[i][-1])
        weighted[j] = tuple(factor*t for t in normalize(lifts[j]))
        assert reflect(weighted[i]) == weighted[j]
        assert reflect(weighted[m]) == weighted[m]
    count = 0
    for a, b in zip(sides[:8], sides[8:]):
        source, target = (list(template(t, weighted)) for t in (a, b))
        assert len(set(source)) == len(set(target)) == 10
        for first, second in zip(source, target):
            assert tuple(normalize(reflect(v)) for v in first) == second
            count += 1
    return count


def check(name, source):
    cells = vt.read_table(source, name)
    p, n, outer, lateral, *_ = vt.geometry(name)
    p = p[:n]
    index = {v: i for i, v in enumerate(p)}
    assert len(index) == n
    triangles = outer + lateral
    check_links(triangles, n)
    surface = [region(p, [face]) for face in triangles]
    flat = 0
    for a, b in combinations(surface, 2):
        flat += all(a.inequalities[0][i] == 0 for i in b.vertices)
        assert intersection(a, b, p, index) == a.vertices & b.vertices
    pairs = len(surface) * (len(surface)-1) // 2

    solids = [region(p, list(combinations(t, 3))) for t in cells]
    starts = (4, 8) if name.startswith("T") else (0, 5, 9, 13, 17)
    counts = Counter()
    images = 0
    for k, (a, b) in enumerate(zip(starts, starts[1:])):
        x, y = list(range(a, a+4)), list(range(b, b+4))
        faces = [(x[i], x[j], y[j], y[i]) for i, j in cycle(range(4))]
        h = region(p, [x, y] + faces)
        patch = lateral[16*k:16*k+16]
        m = n - 4*(len(starts)-1-k)
        assert patch == vt.lateral_triangles(a, b, m)
        images += check_images(p, x, y, list(range(m, m+4)), 12 if a == 0 else 1, patch)
        for t in solids[:len(cells)]:
            hit = intersection(t, h, p, index)
            assert hit <= t.vertices and any(hit <= set(tri) for tri in patch)
            counts[len(hit)] += 1
        for old in solids[len(cells):]:
            expected = set(x) if old is solids[-1] else set()
            assert intersection(old, h, p, index) == expected
        solids.append(h)

    for a, b in combinations(solids[:len(cells)], 2):
        assert intersection(a, b, p, index) == a.vertices & b.vertices
    total = len(solids) * (len(solids)-1) // 2
    profile = [counts[i] for i in range(4)]
    assert sum(profile) == len(cells) * (len(starts)-1) and profile[3] == len(lateral)
    print(name, "surface pairs", pairs, "coplanar", flat, "links", n,
          "solid pairs", total, "tet/frustum", profile, "mapped quads", images)
    return (pairs, flat, n, total, *profile, images)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    paper = Path(__file__).resolve().parents[1] / "paper"
    results = []
    for filename, names in (("tables.tex", ("T0", "P0")), ("newtables.tex", ("T1", "P1"))):
        data = (paper / filename).read_text("utf8")
        results.extend(check(name, data) for name in names)
    totals = tuple(map(sum, zip(*results)))
    assert totals == (6394, 366, 106, 9811, 291, 178, 154, 160, 800)
    print("Totals:", totals, "including", sum(totals[4:8]), "tetrahedron/frustum pairs.")
