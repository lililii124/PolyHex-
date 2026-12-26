"""Exact interface examples. Run python -B checks/verify_interfaces.py.

Uses the standard library and the local geometry reader in verify_tables.
The solid tori are tested as cellular products of a cycle with a disk.
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from pathlib import Path

import verify_tables as vt


def passage():
    text = (Path(__file__).resolve().parents[1] / "paper" / "tables.tex").read_text("utf8")
    tetrahedra = vt.read_table(text, "T0")
    tet = tuple(vt.ALPHABET.index(c) for c in "0D89")
    assert tetrahedra.count(tet) == 1 and tet == (0, 13, 8, 9)
    points, size, _, sides, skin, _, _ = vt.geometry("T0")
    scale = points[1][0]
    p = [tuple(Q(x, scale) for x in v) for v in points[:size]]
    assert vt.det(*(p[i] for i in tet)) > 0
    corners = range(4, 12)
    for first, axis in ((4, 2), (8, 1)):
        cap = set(range(first, first + 4))
        assert {i for i in corners if p[i][axis] == 0} == cap
        assert all(p[i][0] > 0 and sum(p[i]) < 1 and min(p[i]) >= 0 for i in cap)
        assert all(t in skin for t in vt.cap(first))

    # The separating plane exposes a triangle of the tetrahedron and a
    # quadrilateral of the frustum. The midpoint identity proves inclusion.
    level = [x + 5 * (y + z) for x, y, z in p]
    low = Q(5, 3)
    assert [level[i] for i in corners] == [low, low, Q(7, 3), Q(7, 3)] * 2
    assert level[0] == 0 and max(level[i] for i in tet) == low
    contact = {i for i in tet if level[i] == low}
    assert contact == {8, 9, 13} and (8, 9, 13) in sides
    assert p[13] == vt.mean((1, 1), p[5], p[9])
    assert {i for i in corners if level[i] == low} == {4, 5, 8, 9}
    assert {i for i in contact if p[i][1] == 0} == {8, 9}
    assert all(p[i][2] > 0 for i in contact)
    print("T0 0D89 meets the frustum in 89D, a proper part of one lateral facet.")


def end_frustum(face, tip, port, mark):
    """Map the first reference frustum onto a cube face with the specified port."""
    b, = port - {mark}
    c, = (u for u in face - port if sum(x != y for x, y in zip(u, mark)) == 1)
    # Affine coordinates in the basis of base corners 0, 1, 3 and the apex.
    image = [vt.mean((-x-y, 72+x-z, 72+y-z, 2*z), mark, b, c, tip)
             for x, y, z in vt.pyramid_vertices(0)[:9]]
    assert set(image[:4]) == face and image[4] == tip
    assert all(all(0 < t < 1 for t in u) for u in image[5:])
    return image[:4] + image[5:]


def cube():
    center = (Q(1, 2),) * 3
    corners = list(product(range(2), repeat=3))
    # Opposite face pairs are numbered X0,X1,Y0,Y1,Z0,Z1 in order.
    faces = [{v for v in corners if v[i // 2] == i % 2} for i in range(6)]
    tips = [vt.mean((1, 1), center, vt.mean((1,) * 4, *f)) for f in faces]
    tets = {(i, j): (faces[i] & faces[j]) | {tips[i], center}
            for i, j in permutations(range(6), 2) if i // 2 != j // 2}
    assert len(tets) == 24 and all(abs(vt.det(*t)) == Q(1, 8) for t in tets.values())
    cells = dict(tets)
    cells.update({i: f | {tips[i]} for i, f in enumerate(faces)})

    paths, ports = [], set()
    for i, j, k in ((0, 2, 4), (1, 4, 3), (3, 5, 0)):
        route = [i, (i, j), (j, i), (j, k), j]
        paths.append(route)
        first, last = faces[i] & faces[j], faces[j] & faces[k]
        ports.update((frozenset(first), frozenset(last)))
        mark, = first & last
        for a, b in zip(route, route[1:]):
            common = cells[a] & cells[b]
            assert len(common) == 3 and mark in common
        # Signed distances to the two base planes agree only on the common
        # exposed edge. The frusta lie on opposite sides of the bisector.
        for f, port, sign in ((i, first, 1), (j, last, -1)):
            end = end_frustum(faces[f], tips[f], port, mark)
            gap = [sign * (abs(v[i // 2] - i % 2) - abs(v[j // 2] - j % 2)) for v in end]
            assert max(gap) == 0 and {v for v, d in zip(end, gap) if d == 0} == first
    assert len(ports) == 6 and len({v for path in paths for v in path}) == 15
    assert faces[0] & faces[2] == {(0, 0, 0), (0, 0, 1)}

    # Extend the prescribed forest by Kruskal's rule, adding only tetrahedral
    # adjacencies. A postorder sum counts the pyramid leaves below each cut.
    wanted = [(a, b) for path in paths for a, b in zip(path, path[1:])]
    links = [(a, b) for a, b in combinations(tets, 2) if len(tets[a] & tets[b]) == 3]
    group = {v: v for v in cells}
    tree = {v: [] for v in cells}
    for a, b in wanted + links:
        if group[a] != group[b]:
            tree[a].append(b)
            tree[b].append(a)
            group = {v: group[a] if part == group[b] else part for v, part in group.items()}
    assert len(set(group.values())) == 1 and sum(map(len, tree.values())) == 58
    assert all(len(tree[i]) == 1 for i in range(6))
    kept = set()

    def leaves(v, parent=None):
        total = int(v not in tets)
        for w in tree[v]:
            if w != parent:
                count = leaves(w, v)
                if count % 2:
                    kept.add(frozenset((v, w)))
                total += count
        return total

    assert leaves((0, 2)) == 6
    assert kept == set(map(frozenset, wanted)) and len(kept) == 12
    print("Cube: 29 tree edges, 12 odd cuts, 3 paths with a nonconsecutive end contact.")

    edge = {tips[0], center}
    assert edge <= (tets[0, 2] & tets[0, 4])
    assert all((0, 4) not in path for path in paths)
    assert not any(edge <= (cells[a] & cells[b]) for a, b in wanted)

    # Give both endpoints the same label. The apex and center have free
    # projective factors 1 and 2. The physical midpoint pulls back to t=1/3.
    def project(t):
        return vt.mean((1 - t, 2 * t), tips[0], center)

    projected = project(Q(1, 2))
    actual = vt.mean((1, 1), tips[0], center)
    assert (projected[0], actual[0]) == (Q(5, 12), Q(3, 8))
    assert project(Q(1, 3)) == actual
    print("First coordinate: projected reference midpoint 5/12, actual midpoint 3/8.")


def triangle(h):
    """Apply the weight at (0,0) to the two halves of the ten-piece template."""
    half = [(0, 0), (10, 0), (0, 10), (0, 5), (2, 2), (6, 2), (2, 6), (1, 4)]
    # In the triangle (0,0),(2,0),(0,2), the singleton coordinate is
    # (10-u-v)/10. Renormalizing scales both Cartesian coordinates.
    points = [(Q(2*u+v, h*(10-u-v)+u+v), Q(v, h*(10-u-v)+u+v)) for u, v in half]
    tiles = [(4, 5, 6, 7)] + [(i, j, j+4, i+4) for i, j in ((0, 1), (1, 2), (2, 3), (3, 0))]
    grid = [tuple(points[i][::step] for i in t) for t in tiles for step in (1, -1)]
    assert len(set(map(frozenset, grid))) == 10 and all(len(set(q)) == 4 for q in grid)
    edges = Counter(frozenset((q[i-1], q[i])) for q in grid for i in range(4))
    assert set(edges.values()) == {1, 2}
    rim = {e for e in edges if edges[e] == 1}
    assert len(rim) == 4
    assert set().union(*rim) == {(0, 0), (2, 0), (0, 2), (1, 1)}
    return rim, {v for q in grid for v in q}


def solid_torus(n, m):
    """Return parity on the image of the cellular boundary map in degree two."""
    # C_n times a filled m-gon has only boundary edges. Its two-cells are
    # nm exterior quadrilaterals and n meridional disks. Integers encode
    # sets of edges, with the first nm bits reserved for longitudinal edges.
    def bit(i, j):
        return 1 << ((i % n)*m + j % m)

    def rank(rows):
        basis = {}
        for row in rows:
            while row:
                k = row.bit_length()
                if k not in basis:
                    basis[k] = row
                    break
                row ^= basis[k]
        return len(basis)

    count = n*m
    sides = [bit(i, j) ^ bit(i, j+1) ^ ((bit(i, j) ^ bit(i+1, j)) << count)
             for i, j in product(range(n), range(m))]
    disks = [sum(bit(i, j) for j in range(m)) << count for i in range(n)]
    longitude = sum(bit(i, 0) for i in range(n))
    rows = sides + disks
    assert count % 2 == 0 and rank(sides) == count-1
    assert rank(sides + disks[:1]) == rank(rows) == count
    assert rank(rows + [longitude]) == count+1
    # Parity is linear on the row span, so testing the generators suffices.
    return all(bin(row).count("1") % 2 == 0 for row in rows)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    passage()
    cube()
    rim1, v1 = triangle(1)
    rim2, v2 = triangle(2)
    assert rim1 == rim2 and (Q(1, 2),)*2 in v1 - v2 and (Q(1, 3),)*2 in v2 - v1
    print("Singleton weights: same rim, distinct median nodes (1/2,1/2) and (1/3,1/3).")
    assert solid_torus(5, 4) and not solid_torus(6, 3)
    print("Solid tori: 20 faces pass. With 18 faces the three-edge meridian fails.")
