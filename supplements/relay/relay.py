"""An adjacent-pair filling with local projective weight corrections."""
from fractions import Fraction as F
from collections import defaultdict, Counter
import prism as P
import saddle as D
import plan

one = F(1)


def forest(edges, remove=()):
    # A free component scale can always be chosen as one.
    graph = defaultdict(list)
    for i, (a, b, h) in enumerate(edges):
        graph[a]
        graph[b]
        if i in remove:
            continue
        graph[a].append((b, h))
        graph[b].append((a, 1 / h))
    vals = {}
    for start in graph:
        if start in vals:
            continue
        vals[start] = one
        todo = [start]
        for a in todo:
            for b, h in graph[a]:
                if b not in vals:
                    vals[b] = vals[a] * h
                    todo.append(b)
    return vals


def cut_cycles(edges, drops):
    # Maximum-cost forest. Preserve expensive constraints first. The
    # uncut graph is a union of cycles. Deleting k-defects also leaves paths.
    parents = {}

    def root(x):
        parents.setdefault(x, x)
        while x != parents[x]:
            parents[x] = parents[parents[x]]
            x = parents[x]
        return x

    remove = set(drops)
    for i in sorted(range(len(edges)), key=lambda i: i % 3 == 0):
        if i in remove:
            continue
        u, v, _, _ = edges[i]
        x, y = root(u), root(v)
        if x == y:
            remove.add(i)
        else:
            parents[x] = y
    return remove


def weights(rows, simple=False, *, policy="cycles", reserve=()):
    blacks, edges, _ = plan.equations(rows)
    degree = Counter(e for a, b, _, _ in edges for e in (a, b))
    P.need(
        all(d == 2 for d in degree.values()) and all(a != b for a, b, _, _ in edges),
        "invalid edge cycles",
    )
    P.need(policy in ("cycles", "tree", "unit"), "unknown weighting")
    kv = forest(blacks, reserve if policy == "tree" else ())
    drops = {3 * n + i for n, (a, b, k) in enumerate(blacks) if kv[a] * k != kv[b] for i in (1, 2)}
    if policy == "tree":
        required = {3 * n + i for n in reserve for i in (1, 2)}
        P.need(drops <= required, "forest edge mismatch")
        drops = required
    omit = drops if simple else cut_cycles(edges, drops)
    if not simple:
        charge = sum(72 if i % 3 == 0 else 172 for i in omit - drops)
        P.need(2 * charge + 172 * len(drops) <= 416 * len(rows), "cycle charge")
    hv = forest([(v, u, h) for u, v, h, _ in edges], omit)
    if policy == "unit":
        kv = dict.fromkeys(kv, one)
        hv = dict.fromkeys(hv, one)
    if policy == "tree":
        P.need(
            all(i % 3 == 0 for i in omit - drops) and 2 * len(omit - drops) <= len(rows),
            "forest projection",
        )
    out = []
    for i, (a, b, c, d, e, f, r, h, k) in enumerate(rows):
        group = edges[i * 3 : i * 3 + 3]
        ka, kc = kv.get(a, one), kv[c]
        opts = (ka, kc, *(hv[v] for _, v, _, _ in group), (True, True, True))
        target = []
        for j, (u, v, h, _) in enumerate(group):
            target.append((kv.get(u[0], one), kc * k if j else ka, hv[u], hv[v] * h))
        out.append((opts, target, r))
    return out


def costs(group, rho):
    bad0 = group[0][2] != group[0][3]
    P.need(group[0][0] == group[0][1], "fixed corner mismatch")
    bad = sum(a != b or h != g for a, b, h, g in group[1:])
    join = rho == 1 and not bad
    middle = 0 if join else ((108 if rho == 1 else 486) + 192 + 172 * bad)
    return join, bad0, 504 + 72 * bad0 + middle


def count(schedule):
    total = sum(costs(group, rho)[2] for _, group, rho in schedule)
    P.need(total <= 1562 * len(schedule), "pair accounting")
    return total


def options(x, faces, colors, pairs):
    m = len(pairs)

    def score(swap):
        c = {i: v ^ int(swap) for i, v in colors.items()}
        rows = P.inputs(x, faces, c, pairs)
        schedule = weights(rows)
        active = {v for row in rows for v in (row[2], row[4])}
        failed = sum(group[1][0] != group[1][1] for _, group, _ in schedule)
        n = count(schedule)
        P.need(len(active) + 2 * failed <= 2 * m, "forest rank")
        P.need(n <= 1390 * m + 172 * failed, "weighted cycle accounting")
        return (n, swap), len(active)

    first, a = score(False)
    second, b = score(True)
    P.need(len(colors) == 2 * m + 2 and a + b >= m + 2, "sphere vertex accounting")
    P.need(min(first, second)[0] + 86 <= 1519 * m, "two-colour bound")
    return first, second


def local(item):
    x, faces, colors, _, pairs = P.coordinates(item)
    n, swap = min(options(x, faces, colors, pairs))
    return dict(item, relay=True, swap_colors=swap, pairs=pairs, _cells=n)


def half_side(Y, U):
    # Two short triangles meet on Y--M with weights 1:2 at its ends.
    return P.mixed(U, Y, P.middle(U), one, one, F(2), True)


def close(o, s, x, y, ko, ks, ho, hs):
    if ko == ks and ho == hs:
        U = P.paired(o, s, one)
        X, Y = map(P.stationary, (x, y))
        yield P.Block(
            "direct",
            P.mono(U, X, one, ko, False) + half_side(Y, U) + P.mixed(Y, U, X, ho, one, ko, True),
        )
    else:
        m = P.avg((o, s))
        for a, k, h in ((o, ko, ho), (s, ks, hs)):
            # a,x | m,y.  All four faces are short.  Over ax the
            # two singleton values are 1 and h.  Over my both are 1.
            yield from D.saddle(a, x, m, y, one, k, F(2), one, one, h, one, one)


def paired(left, right, o, settings, simple=False, compact=False):
    a, b, c, d = left
    _, _, e, f = right
    opts, targets, rho = settings
    join, adjust, _ = costs(targets, rho) if not simple else (False, False, 0)
    s = o if join else P.avg((*right, o))
    initial = P.window(left, o)
    _, _, b0, c0, d0, _, _ = initial
    x2, _, b1, _, d1, wx1, _ = P.window(right, s)
    P.need(b1 == b0 * rho, "inconsistent projective ratio")
    if compact:
        import axis, ends

        yield from ends.short_end(left, o, initial, opts)
        right_blocks = ends.short_end(right, s, initial, opts, adjust)
    else:
        yield from P.end_pyramid(left, o, initial, opts)
        right_blocks = P.end_pyramid(right, s, initial, opts)
    for block in right_blocks:
        if block.kind == "left" and adjust:
            ka, _, h, _ = targets[0]
            yield from D.saddle(
                s,
                a,
                f,
                x2,
                one,
                ka,
                d1,
                wx1,
                h,
                opts[2] * wx1 / d0,
                one,
                one,
                True,
                False,
                kind="adjust",
            )
            targets = [(ka, ka, h, h), *targets[1:]]
        else:
            yield block
    if join:
        return

    def gate(A, B, W):
        return P.route_faces(A, B, W, b0, c0, d0, b0, opts)

    if compact:
        yield from axis.center(a, b, e, f, o, s, rho, gate, opts, targets)
        return

    if rho == 1 and not simple:
        A, B = map(P.stationary, (a, b))
        U = P.paired(o, s, one)
        yield P.Block(
            "straight", gate(A, B, U) + P.mono(U, A, one, opts[0], False) + half_side(B, U)
        )
    else:
        yield from turn(a, b, o, s, rho, gate, opts)
    for (x, y), args in zip(((a, f), (e, f), (e, b)), targets):
        yield from close(o, s, x, y, *args)


def turn(a, b, o, s, rho, gate, opts):
    r = P.avg((a, b, o, s))
    # The saddle is computed in its reference chart. The two halves
    # exchange B/R and A/O, respectively. Their physical charts agree.
    i, j, u, v = map(P.stationary, (D.I, D.J, D.U, D.V))
    yield from D.join(
        (a, o, b, r), (one,) * 4, gate(i, u, j), P.mixed(i, v, u, one, one, rho), "gate"
    )
    A, B, R, S = map(P.stationary, (a, b, r, s))
    U = P.paired(o, s, one)
    V = P.paired(r, b, rho)
    yield P.Block("turn", gate(A, R, U) + P.fixed(R, U) + P.mono(U, A, one, opts[0], False))
    yield P.Block("transfer", gate(A, V, S) + P.fixed(A, V) + P.fixed(S, V))
    yield P.Block("residual", P.mixed(U, R, B, one, one, rho) + P.fixed(R, U) + half_side(B, U))


def build(x, faces, colors, o, pairs, simple=False):
    settings = weights(P.inputs(x, faces, colors, pairs), simple)
    for (i, j), s in zip(pairs, settings):
        yield from paired(*P.cycles(faces[i], faces[j], colors, x), o, s, simple)
