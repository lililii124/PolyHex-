"""Recognize projective inset rings and lift one incident convex HEX8.

No coordinates have to be fitted numerically. A failed test leaves the
input unchanged. The direct automatic path uses bounded small meshes.
"""
from collections import Counter
from fractions import Fraction as Q
from prism import cross, dot, sub, avg, orient, base_weights, need
from verify_hex import verify, _SIDES
from contact import audit


def model(outer, inner):
    """Find a center P and an affine functional l on the plane of the rim."""
    base_weights(outer)
    base_weights(inner)
    a, b, c = outer[:3]
    u, v = sub(inner[0], a), sub(inner[1], b)
    n = cross(u, v)
    need(any(n), "parallel radial lines")
    t = Q(dot(cross(sub(b, a), v), n)) / dot(n, n)
    p = tuple(x + t * y for x, y in zip(a, u))
    need(orient(a, b, c, p) == 0, "center off plane")
    e, f = sub(b, a), sub(c, a)
    normal = cross(e, f)
    values = []
    for x, y, z in zip(outer, inner, outer[1:] + outer[:1]):
        need(dot(normal, cross(sub(z, x), sub(p, x))) > 0, "center outside rim")
        h = sub(p, y)
        need(any(h), "center on inset")
        j = next(i for i in range(3) if h[i])
        k = Q(y[j] - x[j]) / h[j]
        need(k > 0 and avg([x, p], [Q(1), k]) == y, "nonconcurrent inset")
        values.append(k)
    w, r, s, _ = values
    g = tuple(
        ((r - w) * x + (s - w) * y) / dot(normal, normal)
        for x, y in zip(cross(f, normal), cross(normal, e))
    )

    def coeff(x):
        return w + dot(g, sub(x, a))

    need(all(coeff(x) == k for x, k in zip(outer, values)), "no affine extension")
    return p, coeff


def faces(cell):
    return [tuple(cell[i] for i in q) for q in _SIDES]


def complete(cell, outer, inner, moved):
    need(tuple(moved[v] for v in outer) == inner, "wrong trace")
    cells = [tuple(moved[v] for v in cell)]
    for q in faces(cell):
        if set(q) == set(outer):
            continue
        cells.append(q[::-1] + tuple(moved[v] for v in q[::-1]))
    need(len(cells) == 6, "owner missing")
    return cells


def parallel(cell, outer, inner):
    """Parallel corresponding edges in the chart of the two cap planes."""
    (bottom,) = [q for q in faces(cell) if set(q).isdisjoint(outer)]
    pairs = {}
    for q in faces(cell):
        for a, b in zip(q, q[1:] + q[:1]):
            if a in outer and b in bottom:
                pairs[a] = b

    def lift4(x):
        w = -orient(*bottom[:3], x) - orient(*outer[:3], x)
        need(w > 0, "bad cap planes")
        return tuple(Q(z) / w for z in (*x, 1))

    cap = list(map(lift4, outer))
    inset = list(map(lift4, inner))
    rails = [sub(lift4(pairs[x]), c) for x, c in zip(outer, cap)]
    for i in range(4):
        v, w = sub(cap[i], cap[i - 1]), sub(inset[i], inset[i - 1])
        j = next(k for k, t in enumerate(v) if t)
        need(
            v[j] * w[j] > 0 and all(x * w[j] == y * v[j] for x, y in zip(v, w)),
            "unaligned cap edges",
        )
    # Use exact support tests to accept only positive cells.
    for n in range(1, 33):
        moved = dict(zip(outer, inner))
        good = True
        for v, k, r in zip(outer, inset, rails):
            x, y, z, w = (a + b / (2**n) for a, b in zip(k, r))
            if w <= 0:
                good = False
                break
            moved[pairs[v]] = (x / w, y / w, z / w)
        if good:
            result = complete(cell, outer, inner, moved)
            try:
                verify(result)
                return result
            except ValueError:
                continue
    raise ValueError("no accepted parallel step")


def lift(cell, outer, inner):
    try:
        p, coeff = model(outer, inner)
    except ValueError:
        try:
            return parallel(cell, outer, inner)
        except ValueError:
            import six

            return six.solve(cell, outer, inner)
    a, b, c = outer[:3]
    extra = Q(0)
    for v in cell:
        if v not in outer:
            h = -orient(a, b, c, v)
            need(h > 0, "invalid owner")
            if coeff(v) <= 0:
                extra = max(extra, (1 - coeff(v)) / h)

    def move(v):
        k = coeff(v) - extra * orient(a, b, c, v)
        need(k > 0, "invalid projective contraction")
        return avg([v, p], [Q(1), k])

    moved = {v: move(v) for v in cell}
    return complete(cell, outer, inner, moved)


def find(faces):
    across = {(a, b): i for i, q in enumerate(faces) for a, b in zip(q, q[1:] + q[:1])}
    valence = Counter(x for q in faces for x in q)
    for i, q in enumerate(faces):
        if any(valence[v] != 3 for v in q):
            continue
        side = []
        for a, b in zip(q, q[1:] + q[:1]):
            j = across[b, a]
            w = faces[j]
            k = w.index(b)
            side.append((j, w[(k + 2) % 4], w[(k + 3) % 4]))
        if len({j for j, _, _ in side}) != 4:
            continue
        outer = tuple(a for _, a, _ in side)
        if len(set(outer + q)) != 8 or any(s[2] != outer[(k + 1) % 4] for k, s in enumerate(side)):
            continue
        remove = {i} | {j for j, _, _ in side}
        other = [f for j, f in enumerate(faces) if j not in remove]
        allowed = {frozenset(e) for e in zip(outer, outer[1:] + outer[:1])}
        if any(
            len(v) > 1 and v not in allowed
            for v in (frozenset(f) & frozenset(outer) for f in other)
        ):
            continue
        try:
            base_weights(outer)
            need(all(orient(*outer[:3], x) == 0 for x in q), "warped ring")
        except ValueError:
            continue
        return other + [outer], (outer, q)


def reduce(shell):
    history = []
    while True:
        hit = find(shell)
        if hit is None:
            break
        shell, op = hit
        history.append(op)
    table = {}
    boundary = [[table.setdefault(x, len(table)) for x in q] for q in shell]
    return dict(points=list(table), boundary=boundary), history[::-1]


def restore(cells, history, shell, volume):
    cells = list(cells)
    need(len(cells) + 5 * len(history) <= 200, "direct mesh budget")
    for outer, inner in history:
        (i,) = [j for j, h in enumerate(cells) if any(set(q) == set(outer) for q in faces(h))]
        core, *walls = lift(cells[i], outer, inner)
        cells[i] = core
        cells.extend(walls)
    result = verify(cells, shell, volume)
    contacts = audit(cells)
    return cells, dict(geometry=result, contacts=contacts)
