"""Small exact search for a coarse all-HEX mesh from an oriented boundary.

Each candidate is a bridge between boundary quads or a slice of a bridge.
The dictionary need stores the outward face still to be supplied. A miss
in this restricted search says nothing about existence in general.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from collections import Counter, defaultdict
import argparse
import json

from prism import sub as diff, dot, cross
from verify_hex import _SIDES as FACES

from verify_hex import verify
from contact import audit


def rational(x):
    if type(x) not in (F, str, int):
        raise ValueError("use integer or fraction strings for exact coordinates")
    return F(x)


def mix(a, b, t):
    return tuple(x + (y - x) * t for x, y in zip(a, b))


MAX_CANDIDATES = 1200
MAX_CELLS = 120
MAX_SEARCH = 10000


def key(face):
    i = face.index(min(face))
    return tuple(face[i:]) + tuple(face[:i])


def flip(face):
    return face[:1] + face[:0:-1]


def support(q):
    a, b, c, d = q
    return cross(diff(d, b), diff(c, a)), a


def side(row, p):
    return dot(row[0], diff(p, row[1]))


def read_boundary(d):
    if d.get("locked"):
        raise ValueError("this boundary-only search cannot discard locks")
    faces = d["boundary"]
    if not 6 <= len(faces) <= 72 or len(d["points"]) > 180:
        raise ValueError("small shells only")
    points = [tuple(map(rational, p)) for p in d["points"]]
    if any(len(p) != 3 for p in points):
        raise ValueError("3D coordinates required")
    if any(
        len(q) != 4 or any(type(i) is not int or not 0 <= i < len(points) for i in q) for q in faces
    ):
        raise ValueError("invalid boundary face")
    shell = [tuple(points[i] for i in q) for q in faces]
    edges = Counter((p, r) for q in shell for p, r in zip(q, q[1:] + q[:1]))
    if any(n != 1 or edges[r, p] != 1 for (p, r), n in edges.items()):
        raise ValueError("expected a closed consistently oriented boundary")
    sixvol = 0
    for q in shell:
        a, b, c, e = q
        n, _ = support(q)
        if side((n, a), b) or any(
            dot(n, cross(diff(y, x), diff(z, x))) >= 0
            for x, y, z in zip(q, q[1:] + q[:1], q[2:] + q[:2])
        ):
            raise ValueError("expected strictly convex planar quads")
        sixvol += dot(a, cross(b, c)) + dot(a, cross(c, e))
    if sixvol <= 0:
        raise ValueError("expected outward normals")
    return shell, sixvol / 6


def bridges(shell):
    # Distances to each pair of cap planes are needed for both candidate
    # rejection and rail subdivision. Never use unused input vertices.
    vertices = sorted({p for q in shell for p in q})
    ids = {p: i for i, p in enumerate(vertices)}
    caps = [tuple(ids[p] for p in q) for q in shell]
    planes = [support(q) for q in shell]
    values = [[side(f, p) for p in vertices] for f in planes]
    for i, j in combinations(range(len(shell)), 2):
        a, b = values[i], values[j]
        if min(a[k] for k in caps[j]) <= 0 or min(b[k] for k in caps[i]) <= 0:
            continue
        base = caps[i][::-1]
        for shift in range(4):
            top = caps[j][shift:] + caps[j][:shift]
            cell = tuple(vertices[t] for t in base + top)
            try:
                verify([cell])
            except ValueError:
                continue
            yield cell
            # In each plane of the pencil A/(A+B)=s take all four
            # intersections with the rails. The same s need not be the
            # Euclidean interpolation parameter on the four rails.
            cuts = sorted({p / (p + q) for p, q in zip(a, b) if p > 0 and q > 0})
            if not 1 <= len(cuts) <= 12:
                continue
            previous = cell[:4]
            for s in cuts + [F(1)]:
                current = tuple(
                    mix(vertices[v], vertices[w], s * b[v] / ((1 - s) * a[w] + s * b[v]))
                    for v, w in zip(base, top)
                )
                yield previous + current
                previous = current


def find_mesh(data):
    shell, volume = read_boundary(data)
    cells, stats = search_pool(shell, volume, False)
    if cells is not None or stats["status"] != "no match" or not stats["tested"]:
        return cells, stats
    return search_pool(shell, volume, True)


def search_pool(shell, volume, allow_new):
    missing = {frozenset(q): key(q) for q in shell}
    if len(missing) != len(shell):
        raise ValueError("repeated boundary face")
    cells, signs, choices, seen = [], [], defaultdict(list), set()
    verts = {p for f in shell for p in f}
    for block in bridges(shell):
        group = frozenset(block)
        if (not allow_new and not group <= verts) or group in seen:
            continue
        seen.add(group)
        if len(seen) > MAX_CANDIDATES:
            return None, dict(status="candidate budget", tested=len(seen))
        quads = [key(tuple(block[k] for k in q)) for q in FACES]
        if any(missing.get(frozenset(q), q) != q for q in quads):
            continue
        # No prescribed vertex may sit in a candidate other than at a corner.
        planes = [support(q) for q in quads]
        xyz = [(min(t), max(t)) for t in zip(*block)]
        if any(
            all(a <= v <= b for v, (a, b) in zip(point, xyz))
            and all(side(f, point) >= 0 for f in planes)
            for point in verts - group
        ):
            continue
        for q in quads:
            choices[q].append(len(cells))
        cells.append(block)
        signs.append([(frozenset(q), q) for q in quads])
    stats = dict(
        tested=len(seen), candidates=len(cells), states=0, allow_new=allow_new, status="no match"
    )

    def search(need, closed, path):
        stats["states"] += 1
        if not need:
            answer = [cells[i] for i in path]
            try:
                check = verify(answer, shell, volume)
                contacts = audit(answer)
            except ValueError:
                return None
            stats.update(status="verified", geometry=check, contacts=contacts)
            return answer
        if len(path) >= MAX_CELLS:
            stats["status"] = "cell budget"
            return None
        query = min(need.values(), key=lambda t: len(choices.get(t, ())))
        for i in choices.get(query, ()):
            if stats["states"] >= MAX_SEARCH:
                stats["status"] = "search budget"
                return None
            if any(k in closed or need.get(k, q) != q for k, q in signs[i]):
                continue
            later, done = dict(need), set(closed)
            for k, q in signs[i]:
                if k in later:
                    del later[k]
                    done.add(k)
                else:
                    later[k] = flip(q)
            ans = search(later, done, path + [i])
            if ans is not None:
                return ans
        return None

    return search(missing, set(), []), stats


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("boundary", type=Path)
    p.add_argument("--show", action="store_true")
    args = p.parse_args()
    blocks, report = find_mesh(json.loads(args.boundary.read_bytes()))
    if args.show and blocks:
        report["mesh"] = blocks
    print(json.dumps(report, default=str, indent=2))
