"""Plan general solids from a conforming boundary-respecting tetrahedralization.

The input tetrahedra are a geometric precondition. We check incidence,
orientation, volume and the mod-two obstruction. No final HEX8s are expanded.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path
import argparse, json

import tiles, axis
from prism import avg, base_weights, need, orient, cross, sub


def edges(cycle):
    return [tuple(sorted(e)) for e in zip(cycle, cycle[1:] + cycle[:1])]


def canonical(q):
    i = q.index(min(q))
    return q[i:] + q[:i]


def outward(p, x, f):
    u = orient(*(p[v] for v in f[:3]), x)
    need(u != 0, "flat support")
    return canonical(f if u < 0 else f[::-1])


def cocycle(tets, quads):
    prescribed = {e: 1 for f in quads for e in edges(f)}
    pivot = {}
    for t in tets:
        for f in combinations(t, 3):
            row = set()
            rhs = 0
            for e in edges(f):
                if e in prescribed:
                    rhs ^= prescribed[e]
                else:
                    row.add(e)
            while row:
                e = max(row)
                if e not in pivot:
                    pivot[e] = row, rhs
                    break
                s, b = pivot[e]
                row = row ^ s
                rhs ^= b
            else:
                need(rhs == 0, "mod-two obstruction")
    p = defaultdict(int, prescribed)
    for e, (s, b) in sorted(pivot.items()):
        p[e] = b ^ (sum(p[v] for v in s if v != e) % 2)
    for t in tets:
        for f in combinations(t, 3):
            need(sum(p[e] for e in edges(f)) % 2 == 0, "edge equation")
    return p


def seed(data):
    pts = [tuple(map(Q, v)) for v in data["points"]]
    quads = [tuple(f) for f in data["boundary"]]
    tets = [tuple(t) for t in data["tetrahedra"]]
    need(pts and tets and quads and len(set(pts)) == len(pts), "empty or duplicate input")
    need(all(len(p) == 3 for p in pts), "3D coordinates required")
    need(not data.get("locked"), "interior locks not supported")
    need(len(quads) % 2 == 0, "odd boundary")
    for f in quads + tets:
        need(
            len(f) == len(set(f)) == 4 and all(type(i) is int and 0 <= i < len(pts) for i in f),
            "indices",
        )
    for f in quads:
        base_weights(tuple(pts[i] for i in f))
    volume = Q(0)
    side = {}
    for t in tets:
        v = abs(orient(*(pts[i] for i in t)))
        need(v != 0, "flat tetrahedron")
        volume += v
        x = avg([pts[i] for i in t])
        for f in combinations(t, 3):
            key = tuple(sorted(f))
            q = outward(pts, x, f)
            if key in side:
                need(side[key] == canonical(q[::-1]), "unpaired seed triangle")
                side[key] = None
            else:
                side[key] = q
    boundary = {v for v in side.values() if v is not None}
    diagonals = []
    for f in quads:
        options = []
        for r in (f, f[1:] + f[:1]):
            a, b, c, d = r
            pair = {canonical((a, b, c)), canonical((a, c, d))}
            if pair <= boundary:
                options.append((tuple(sorted((a, c))), pair))
        need(len(options) == 1, "each input quadrilateral must comprise its own two triangles")
        edge, tri = options[0]
        boundary -= tri
        diagonals.append(edge)
    need(not boundary and len(set(diagonals)) == len(quads), "incorrect prescribed boundary")
    return pts, tets, quads, diagonals, volume / 6


def descendants(f, marks, offset):
    # Keep the input orientation. Only original edges are split.
    parts = [f]
    for d, (a, b) in sorted((marks[e], e) for e in combinations(sorted(f), 2) if e in marks):

        def children(old):
            if a not in old or b not in old:
                yield old
            else:
                for v in (a, b):
                    yield tuple(offset + d if w == v else w for w in old)

        parts = [new for old in parts for new in children(old)]
    return parts


def inherited_values(p, diags, offset, a, b):
    def rep(v):
        return v if v < offset else diags[v - offset][0]

    i, j = rep(a), rep(b)
    return 0 if i == j else p[tuple(sorted((i, j)))]


def layout(pts, tets, quads, diags):
    offset = len(pts)
    marks = {e: k for k, e in enumerate(diags)}
    old = defaultdict(list)
    for i, t in enumerate(tets):
        for f in combinations(sorted(t), 3):
            old[f].append(i)
    owned = [[] for _ in tets]
    common = [set(t) for t in tets]
    for k, (q, d) in enumerate(zip(quads, diags)):
        f, g = [tuple(sorted((*d, v))) for v in q if v not in d]
        (i,) = old[f]
        (j,) = old[g]
        need(i != j, "both halves in one seed tetrahedron")
        # Prefer to collect neighboring bases at the same tetrahedron.
        if (len(owned[i]), -i) < (len(owned[j]), -j):
            i, j, f, g = j, i, g, f
        owned[i].append(k)
        common[i].intersection_update(f)
        del old[f]
        old[g].append(i)
    need(all(common) and len(old) == 2 * len(tets), "bad coarse incidence")
    anchors = [avg([pts[v] for v in sorted(f)]) for f in common]
    centers = [avg([pts[v] for v in t]) for t in tets]
    group = {}
    exposed = [[] for _ in tets]
    for face, (i, j) in old.items():
        f = outward(pts, centers[i], face)
        children = descendants(f, marks, offset)
        group[children[0]] = (i, j)
        for q in children:
            exposed[i].append(q)
            exposed[j].append(q[::-1])
    return owned, anchors, centers, group, exposed


def place(pts, tets, quads, diags, owned, anchors, centers, exposed):
    offset = len(pts)
    marks = {e: k for k, e in enumerate(diags)}
    directions = []
    for f, (a, b) in zip(quads, diags):
        x, y, z = [pts[i] for i in f[:3]]
        normal = cross(sub(y, x), sub(z, x))
        size = max(map(abs, normal))
        directions.append((avg([pts[a], pts[b]]), tuple(w / size for w in normal)))
    # At zero displacement, each family is an ordinary tetrahedral
    # subdivision. Only the added pyramids flatten there.
    stages = []
    for t in tets:
        sign = orient(*(pts[v] for v in t))
        stages.extend((u, sign) for u in descendants(t, marks, offset))
    step = Q(1)
    while True:
        moved = pts + [sub(x, tuple(step * y for y in d)) for x, d in directions]
        if all(orient(*(moved[v] for v in t)) * sign > 0 for t, sign in stages) and all(
            orient(*(moved[v] for v in f), a) < 0
            for shell, a in zip(exposed, anchors)
            for f in shell
        ):
            break
        step /= 2
    kernels = []
    for i, (a, c) in enumerate(zip(anchors, centers)):
        # Linearity of each determinant gives a strict rational step.
        u = Q(1)
        for f in exposed[i]:
            tri = tuple(moved[v] for v in f)
            s, t = orient(*tri, a), orient(*tri, c)
            if t >= 0:
                u = min(u, s / (2 * (s - t)))
        center = avg([a, c], [1 - u, u])
        for k in owned[i]:
            need(orient(*(pts[v] for v in quads[k][:3]), center) < 0, "base visibility")
        need(
            all(orient(*(moved[v] for v in f), center) < 0 for f in exposed[i]), "strict visibility"
        )
        kernels.append(center)
    return moved, kernels, step, len(stages)


def toggle(incident, n, owned):
    # Solve the parity equations from the leaves towards the root.
    graph = defaultdict(list)
    for f, (i, j) in incident.items():
        graph[i].append((j, f))
        graph[j].append((i, f))
    parent = {0: None}
    order = [0]
    for i in order:
        for j, f in graph[i]:
            if j not in parent:
                parent[j] = i, f
                order.append(j)
    need(len(order) == n, "handle one connected solid per call")
    odd = [len(qs) % 2 == 1 for qs in owned]
    flips = set()
    for j in reversed(order[1:]):
        if odd[j]:
            i, f = parent[j]
            odd[i] = not odd[i]
            flips.add(f)
    need(not odd[0], "inconsistent parity")
    return flips


def assemble(data, inspect=None):
    """Call inspect(index,local_boundary) one parent at a time, when supplied."""
    tiles.audit()
    pts, tets, quads, diags, vol = seed(data)
    T, F = len(tets), len(quads)
    offset = len(pts)
    p = cocycle(tets, quads)
    owned, anchors, centers, graph, exposed = layout(pts, tets, quads, diags)
    pts, kernels, step, small_tets = place(
        pts, tets, quads, diags, owned, anchors, centers, exposed
    )
    shells = [[tuple(sorted(f)) for f in shell] for shell in exposed]
    incident = Counter(f for shell in shells for f in shell)
    need(all(n == 2 for n in incident.values()), "internal triangle multiplicity")
    graph = {tuple(sorted(f)): v for f, v in graph.items()}
    flips = toggle(graph, T, owned)
    split_edges = {
        f: [e for e in edges(f) if not inherited_values(p, diags, offset, *e)] for f in incident
    }
    need(all(len(es) in (1, 3) for es in split_edges.values()), "triangle coloring")

    def cost(toggles):
        return F + 2 * sum(
            6 if f in toggles else 3 if len(es) == 3 else 5 for f, es in split_edges.items()
        )

    alternative = set(graph) - flips
    if cost(alternative) < cost(flips):
        flips = alternative

    def faces(f):
        zeros = split_edges[f]
        three = len(zeros) == 3
        seq = f if three else (*zeros[0], next(i for i in f if i not in zeros[0]))
        return tiles.tile([pts[i] for i in seq], three, f in flips)

    pending = {}
    total = 0
    implicit_total = 0
    frequencies = Counter()
    pure_count = 0
    discount = 0
    marked = set(diags)
    max_faces = 0
    volume = Q(0)
    for i, center in enumerate(kernels):
        loops = [q for f in shells[i] for q in faces(f)]
        loops.extend(tuple(pts[a] for a in quads[j]) for j in owned[i])
        need(loops and len(loops) % 2 == 0 and len(loops) <= 60, "invalid local face budget")
        total += len(loops)
        max_faces = max(max_faces, len(loops))
        nodes = {}
        boundary = []
        for q in loops:
            v = orient(*q[:3], center)
            need(v, "degenerate support")
            seq = canonical(q if v < 0 else q[::-1])
            volume -= sum(orient(seq[0], seq[k], seq[k + 1], center) for k in (1, 2))
            key = frozenset(q)
            if key in pending:
                need(pending.pop(key) == canonical(seq[::-1]), "oriented interface mismatch")
            else:
                pending[key] = seq
            boundary.append([nodes.setdefault(v, len(nodes)) for v in seq])
        item = axis.local(dict(points=list(nodes), boundary=boundary, kernel=center))
        frequencies[item["axis"]] += 1
        if all(p[tuple(sorted(e))] == 0 for e in combinations(tets[i], 2)):
            pure_count += 1
            d = sum(tuple(sorted(e)) in marked for e in combinations(tets[i], 2))
            t = sum(f in flips for f in shells[i])
            need(t <= 4 and len(loops) == 12 + 6 * d + 3 * t, "monochromatic signature")
            need(item["_cells"] <= 164 * len(loops) + 3156 * t, "unit schedule bound")
            discount += max(0, 6 * d - 27)
        implicit_total += item["_cells"]
        if inspect:
            inspect(i, item)
    need(
        Counter(pending.values()) == Counter(canonical(tuple(pts[a] for a in f)) for f in quads),
        "changed shell",
    )
    need(volume == 6 * vol, "volume mismatch")
    need(total == cost(flips) and total <= 54 * T - 5 * F, "budget")
    need(total <= 45 * T + discount + F, "discounted incidence budget")
    need(implicit_total + 516 * T <= 607 * (total - discount), "forest budget")
    need(implicit_total <= 26799 * T + 607 * F, "uniform budget")
    return dict(
        seed_tetrahedra=T,
        parents=T,
        absorbed_pyramids=F,
        by_bases=dict(sorted(Counter(map(len, owned)).items())),
        temporary_tetrahedra=small_tets,
        step=str(step),
        interfaces=len(incident),
        mixed=sum(len(es) == 1 for es in split_edges.values()),
        even_templates=len(flips),
        local_quads=total,
        largest_parent=max_faces,
        implicit_cells=implicit_total,
        weighting=dict(sorted(frequencies.items())),
        monochromatic=pure_count,
        volume=str(vol),
        prescribed_quads=F,
        expanded_cells=0,
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("input", type=Path)
    a.add_argument("--parent", type=int)
    args = a.parse_args()
    data = json.loads(args.input.read_bytes())

    def show(i, item):
        if i == args.parent:
            print(json.dumps(item, default=str))

    result = assemble(data, show)
    if args.parent is None:
        print(json.dumps(result))
    else:
        need(0 <= args.parent < result["parents"], "missing parent")
