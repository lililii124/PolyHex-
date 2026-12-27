"""Exact six-cell decision for a convex planar one-ring cap.

Precondition: a valid cube-type convex HEX8, its outward oriented cap
and a strict coplanar inset with four strictly convex panels. The inputs
use ordinary VTK vertex order and the cyclic order of the given cap.
The decision is local to this hexahedron. Use without float coordinates.
"""
from fractions import Fraction as Q
from verify_hex import _SIDES, verify
from contact import audit


class NoSix(ValueError):
    """Infeasible six-cell topology for a valid input."""


def exact(v):
    if len(v) != 3 or any(type(t) not in (int, str, Q) for t in v):
        raise ValueError("use exact triples")
    return tuple(map(Q, v))


def check(condition):
    if not condition:
        raise ValueError("incorrect input or implementation error")


def mul(c, v):
    return tuple(c * x for x in v)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det(a, b, c, d):
    def minor(i, j, k):
        return (
            b[i] * (c[j] * d[k] - c[k] * d[j])
            - b[j] * (c[i] * d[k] - c[k] * d[i])
            + b[k] * (c[i] * d[j] - c[j] * d[i])
        )

    return (
        a[0] * minor(1, 2, 3)
        - a[1] * minor(0, 2, 3)
        + a[2] * minor(0, 1, 3)
        - a[3] * minor(0, 1, 2)
    )


def interpolate(rows, values):
    m = [list(r) + [v] for r, v in zip(rows, values)]
    for i in range(4):
        j = next(k for k in range(i, 4) if m[k][i])
        m[i], m[j] = m[j], m[i]
        m[i] = mul(1 / m[i][i], m[i])
        for k in range(4):
            if i != k:
                m[k] = sub(m[k], mul(m[k][i], m[i]))
    return tuple(row[4] for row in m)


def ratio(a, b):
    k = next(i for i, x in enumerate(b) if x)
    r = a[k] / b[k]
    check(r > 0 and mul(r, b) == a)
    return r


def faces(h):
    return [tuple(h[i] for i in q) for q in _SIDES]


def dehomogenize(v):
    check(v[3] > 0)
    return mul(1 / v[3], v[:3])


def solve(cell, outer, inner, cert=None):
    """Return six exact cells or raise NoSix on a negative answer."""
    if cert is None:
        cert = {}
    cell, outer, inner = [tuple(map(exact, seq)) for seq in (cell, outer, inner)]
    volume = verify([cell])["volume"]
    walls = faces(cell)
    (opposite,) = [w for w in walls if not (set(w) & set(outer))]
    check(len(outer) == len(inner) == 4 and any(set(w) == set(outer) for w in walls))
    pairs = {a: b for q in walls for a, b in zip(q, q[1:] + q[:1]) if a in outer and b in opposite}
    bottom = tuple(pairs[v] for v in outer)
    shell = (
        [w for w in walls if set(w) != set(outer)]
        + [inner]
        + [(outer[i - 1], outer[i], inner[i], inner[i - 1]) for i in range(4)]
    )

    # Inward support forms T and D yield a parallel chart T+D=1.
    def hat(x):
        return (*x, Q(1))

    def height(loop, x):
        return det(*(hat(u) for u in loop[:3]), hat(x))

    def chart(v):
        t, d = height(outer, v), height(opposite, v)
        check(t >= 0 and d >= 0 and t + d > 0)
        return mul(1 / (t + d), hat(v))

    B, C, K = [list(map(chart, seq)) for seq in (bottom, outer, inner)]
    check(all(height(outer, k) == 0 for k in inner))
    nxt = [1, 2, 3, 0]
    slopes = [ratio(sub(B[j], B[i]), sub(C[j], C[i])) for i, j in enumerate(nxt)]

    # h_i is proportional to g(K_i) (the reciprocal extrapolation).
    h = [Q(1)]
    for i, j in enumerate(nxt):
        left = det(B[0], C[i], C[j], K[i])
        right = det(B[0], C[i], C[j], K[j])
        check(left * right > 0)
        h.append(h[-1] * right / left)
    cert["product"] = 1 / h[4]
    if h[4] != 1:
        raise NoSix("inconsistent product of panel distances")
    G = interpolate(K[:3] + [B[0]], h[:3] + [Q(0)])
    if dot(G, K[3]) != h[3]:
        raise NoSix("reciprocals are not affine on the inset")
    g = [dot(G, v) for v in C]
    check(min(g) > 0)
    c = [mul(1 / q, v) for v, q in zip(C, g)]
    k = [mul(1 / q, v) for v, q in zip(K, h)]
    rho = [ratio(sub(k[j], k[i]), sub(c[j], c[i])) for i, j in enumerate(nxt)]
    coeff = [dot(G, v) for v in B]
    b0 = [v - min(coeff) for v in coeff]
    d, e = [1 / q for q in g], [1 / q for q in h]
    delta0 = min(e)

    def params(eps):
        b = [v + eps for v in b0]
        alpha = [(v - delta0 + eps) / w for v, w in zip(e, d)]
        beta = [a + (r - a) * u * w / s for a, r, u, w, s in zip(alpha, rho, b, d, slopes)]
        return b, alpha, beta

    b, alpha, beta = params(Q(0))
    cert.update(g=g, h=h[:4], rho=rho, b0=b, alpha0=alpha, beta0=beta)
    if any(r <= 0 and (u or a) for r, u, a in zip(beta, b, alpha)):
        raise NoSix("some intermediate edge must reverse or collapse")

    eps = delta0 / 2
    while True:
        b, alpha, beta = params(eps)
        if min(beta) > 0:
            break
        eps /= 2
    cert.update(eps=eps, alpha=alpha, beta=beta)
    v = [
        tuple(x + a * (y - z) for x, y, z in zip(ki, mul(1 / bi, Bi), ci))
        for ki, Bi, ci, bi, a in zip(k, B, c, b, alpha)
    ]
    V = list(map(dehomogenize, v))
    moved = dict(zip(outer + bottom, inner + tuple(V)))
    cells = [tuple(moved[x] for x in cell)]
    for q in walls:
        if set(q) != set(outer):
            cells.append(q[::-1] + tuple(moved[x] for x in q[::-1]))
    cert["geometry"] = verify(cells, shell, volume)
    cert["pairs"] = audit(cells)["pairs"]
    return cells


def lift(cell, outer, inner):
    return solve(cell, outer, inner)
