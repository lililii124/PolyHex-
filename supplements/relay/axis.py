"""Axial filling for a complete cyclic fan of mirrored triangle patches."""
from fractions import Fraction as F
import prism as P


def axial_block(U, upper, kind="axis"):
    """U = prism.paired(o,s,1). Each OXY sector fixes X,Y individually.

    The rim edges are exactly the subedges of the polygonal link. There
    need not be a single physical plane containing all of this link.
    """
    P.need(U.factor == 1 and U.p != U.other, "an affine axis is required")
    pole = P.comb((U, U.reflected()), (F(2), F(1)))
    return P.Block(kind, list(upper), pole=pole)


def axial_relay(a, b, e, f, o, s, r, rho, gate, targets):
    """Use after first-row repair and the other two compatibility tests."""
    P.need(all(k == l and h == g for k, l, h, g in targets[1:]), "incompatible radial data")
    P.need(targets[0][0] == targets[0][1], "first black weight")
    one = F(1)
    A, B, R = map(P.stationary, (a, b, r))
    U = P.paired(o, s, one)
    upper = gate(A, R, U) + P.mixed(U, R, B, one, one, rho)
    for (x, y), (k, _, h, _) in zip(((a, f), (e, f), (e, b)), targets):
        X, Y = map(P.stationary, (x, y))
        upper += P.mixed(Y, U, X, h, one, k, True)
    return axial_block(U, upper)


def center(a, b, e, f, o, s, rho, gate, opts, targets):
    import relay as L
    import saddle as D
    from ends import Weld

    one = F(1)
    A, B, S = map(P.stationary, (a, b, s))
    U = P.paired(o, s, one)
    if rho == 1:
        yield P.Block(
            "straight", gate(A, B, U) + P.mono(U, A, one, opts[0], False) + L.half_side(B, U)
        )
    else:
        r = P.avg((a, b, o, s))
        i, j, u, v = map(P.stationary, (D.I, D.J, D.U, D.V))
        yield from D.join(
            (a, o, b, r), (one,) * 4, gate(i, u, j), P.mixed(i, v, u, one, one, rho), "gate"
        )
        R = P.stationary(r)
        V = P.paired(r, b, rho)
        yield P.Block("transfer", gate(A, V, S) + P.fixed(A, V) + P.fixed(S, V))
        if all(k == t and h == g for k, t, h, g in targets):
            yield axial_relay(a, b, e, f, o, s, r, rho, gate, targets)
            return
        # The triangle ROS is internal. Both sectors have the same pole
        # on ROS and generate identical side faces there.
        pole = P.comb((R, U, P.middle(U)), (one, one, one))
        yield Weld(
            "weldOS",
            gate(A, R, U) + P.mono(U, A, one, opts[0], False),
            P.mixed(U, R, B, one, one, rho) + L.half_side(B, U),
            pole,
        )
    for (x, y), args in zip(((a, f), (e, f), (e, b)), targets):
        yield from L.close(o, s, x, y, *args)


def nonforest(rows):
    roots = {}

    def find(x):
        roots.setdefault(x, x)
        while roots[x] != x:
            roots[x] = roots[roots[x]]
            x = roots[x]
        return x

    extra = set()
    for i, row in enumerate(rows):
        a, b = find(row[2]), find(row[4])
        P.need(row[2] != row[4], "black loop")
        if a == b:
            extra.add(i)
        else:
            roots[a] = b
    return extra


def schedule(rows, policy):
    import relay

    return relay.weights(rows, policy=policy, reserve=nonforest(rows) if policy == "tree" else ())


def cost(settings):
    _, targets, rho = settings
    P.need(targets[0][0] == targets[0][1], "first black weight")
    correct = targets[0][2] != targets[0][3]
    bad = sum(k != t or h != g for k, t, h, g in targets[1:])
    if not bad:
        middle = 0 if rho == 1 else 462
    else:
        middle = (108 if rho == 1 else 442) + 3 * 64 + 172 * bad
    return 328 + 74 * correct + middle


def count(seq):
    return sum(map(cost, seq))


def options(x, faces, colors, pairs):
    m = len(pairs)
    scores = []
    active = 0
    for swap in (False, True):
        c = {i: v ^ int(swap) for i, v in colors.items()}
        rows = P.inputs(x, faces, c, pairs)
        a = len({v for row in rows for v in (row[2], row[4])})
        active += a
        r = m - len(nonforest(rows))
        P.need(a <= 2 * r, "active vertex count")
        tree = count(schedule(rows, "tree"))
        P.need(tree + 516 * r <= 1343 * m, "tree estimate")
        n, policy = min(
            (tree, "tree"),
            (count(schedule(rows, "cycles")), "cycles"),
            (count(schedule(rows, "unit")), "unit"),
        )
        scores.append((n, swap, policy))
    P.need(len(colors) == 2 * m + 2 and active >= m + 4, "active endpoint estimate")
    P.need(min(scores)[0] + 516 <= 1214 * m, "two-colour estimate")
    return scores


def local(item):
    x, faces, colors, _, pairs = P.coordinates(item)
    n, swap, policy = min(options(x, faces, colors, pairs))
    return dict(item, axis=policy, swap_colors=swap, pairs=pairs, _cells=n)


def build(x, faces, colors, o, pairs, policy):
    import relay

    settings = schedule(P.inputs(x, faces, colors, pairs), policy)
    for (i, j), s in zip(pairs, settings):
        total = 0
        for block in relay.paired(*P.cycles(faces[i], faces[j], colors, x), o, s, compact=True):
            total += block.count
            yield block
        P.need(total == cost(s), "predicted pair cost")
