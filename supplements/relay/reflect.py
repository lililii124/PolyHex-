"""Exact mixed-triangle and reflection templates (PolyHex Secs. 6-7).

Public vertices are physical rational triples. Internally a point is stored
together with its mirror as nine integers (U[4], V[4], d). U/d and V/d are
homogeneous vectors in one invariant affine chart. Use the common denominator
when taking affine combinations. Dehomogenize only after the filling.
"""

from fractions import Fraction as Q
from math import gcd, lcm


def _positive(*values):
    q = tuple(map(Q, values))
    if not all(t > 0 for t in q):
        raise ValueError("expected positive weights")
    return q


def _pair(x, y, a, b):
    if len(x) != 3 or len(y) != 3:
        raise ValueError("expected rational triples")
    A = tuple(a * Q(t) for t in x) + (a,)
    B = tuple(b * Q(t) for t in y) + (b,)
    terms = A + B
    D = lcm(*(t.denominator for t in terms))
    return tuple(t.numerator * (D // t.denominator) for t in terms) + (D,)


def _mirror(p):
    return p[4:8] + p[:4] + p[8:]


def _mean(points, weights):
    """Affine chart average with nonnegative weights, reduced for shared vertices."""
    D = lcm(*(p[8] for p in points))
    w = [a * (D // p[8]) for a, p in zip(weights, points)]
    total = tuple(sum(a * t for a, t in zip(w, row)) for row in zip(*points))
    common = gcd(*total)
    return total if common == 1 else tuple(t // common for t in total)


def _five(s, i, j, hs, wi, wj):
    # The barycentric triple at the paper's half-triangle coordinates (a,b)
    # is proportional to (20-2a-2b, 2a+b, b) relative to (s,i,j).
    D = lcm(hs.denominator, wi.denominator, wj.denominator)
    S, I, J = (int(t * D) for t in (hs, wi, wj))

    def node(a, b, c):
        return _mean((s, i, j), (a * S, b * I, c * J))

    outer = (s, i, node(0, 1, 1), node(2, 1, 1))
    inner = (node(6, 3, 1), node(2, 7, 1), node(2, 5, 3), node(5, 3, 2))
    return [inner] + [(outer[k - 1], outer[k], inner[k], inner[k - 1]) for k in (1, 2, 3, 0)]


def _ten(s, i, j, hs, wi, wj):
    return _five(s, i, j, hs, wi, wj) + [q[::-1] for q in _five(s, j, i, hs, wj, wi)]


def _world(h):
    a, b, c, d = h
    if d <= 0:
        raise ValueError("invalid homogeneous denominator")
    return Q(a, d), Q(b, d), Q(c, d)


def triangle(s, i, j, hs, wi, wj):
    """Ten quads in the orientation of (s,i,j), with the zero edge i-j."""
    S, I, J = (_pair(p, p, 1, 1) for p in (s, i, j))
    faces = _ten(S, I, J, *_positive(hs, wi, wj))
    table = {v: _world(v[:4]) for v in {p for f in faces for p in f}}
    return [tuple(table[v] for v in f) for f in faces]


def _orientation(a, b, c, d):
    """Sign at corner zero with homogeneous denominators cleared."""
    x, y, z, w = a
    i, j, k = b[0] * w - b[3] * x, b[1] * w - b[3] * y, b[2] * w - b[3] * z
    l, m, n = c[0] * w - c[3] * x, c[1] * w - c[3] * y, c[2] * w - c[3] * z
    r, s, t = d[0] * w - d[3] * x, d[1] * w - d[3] * y, d[2] * w - d[3] * z
    return i * (m * t - n * s) + j * (n * r - l * t) + k * (l * s - m * r)


def _fill(upper, p, rim_count, index=None):
    # The first four entries per upper face are the nested layers.
    # The remaining rim entries follow the original boundary-edge order.
    rim_pair = None
    if index is not None:
        split = 4 * len(upper)
        if type(index) is not int or not 0 <= index < split + rim_count:
            raise IndexError(index)
        if index < split:
            upper = [upper[index // 4]]
        else:
            rim_edges = [
                (v, w)
                for f in upper
                for v, w in zip(f, f[1:] + f[:1])
                if v[:4] == v[4:8] and w[:4] == w[4:8]
            ]
            if len(rim_edges) != rim_count:
                raise ValueError("wrong number of mirror edges")
            rim_pair = rim_edges[index - split]
            upper = [rim_pair]
    # Each chart difference U-V is parallel to p-m. One nonzero component
    # measures signed height, up to a single common scale.
    dp = p[8]
    direction = tuple(p[k] - p[k + 4] for k in range(4))
    axis = next((k for k, t in enumerate(direction) if t), None)
    if axis is None:
        raise ValueError("missing transverse direction")
    eta = abs(direction[axis])
    sign = 1 if direction[axis] > 0 else -1
    levels = {}
    points = {}
    for face in upper:
        for v in face:
            if v in levels:
                continue
            y = sign * (v[axis] - v[axis + 4])
            if y < 0 or any(eta * (v[k] - v[k + 4]) != y * direction[k] for k in range(4)):
                raise ValueError("incompatible upper vertex or reflection multipliers")
            dv = v[8]
            # q = (v+p)/2. In the invariant chart the point on the mirror
            # is r = ((eta+y)m + eta(v+p))/(3 eta+y), with m the mirror of p.
            # Cancel scalar denominators before final world dehomogenization.
            q = tuple(dp * v[k] + dv * p[k] for k in range(8))
            r = tuple((eta * dv + y * dp) * p[k + 4] + eta * q[k] for k in range(4))
            levels[v] = (v[:4], q[:4], r, q[4:], v[4:8])
            if index is not None:
                continue
            for h in levels[v]:
                if h not in points:
                    points[h] = _world(h)

    cells = []

    def emit(a, b):
        h = a + b
        det = _orientation(h[0], h[1], h[3], h[4])
        if not det:
            raise ValueError("flat reflected cell")
        if det < 0:
            h = (h[0], h[3], h[2], h[1], h[4], h[7], h[6], h[5])
        if index is not None:
            return tuple(_world(x) for x in h)
        cells.append(tuple(points[x] for x in h))

    if index is not None:
        if rim_pair is not None:
            return emit(*(levels[v][:4] for v in rim_pair))
        top, q, r, m, bottom = zip(*(levels[v] for v in upper[0]))
        return emit(*((top, q), (q, r), (bottom, m), (m, r))[index % 4])

    rim = []
    for face in upper:
        verts = [levels[v] for v in face]
        top, q, r, mirror_q, bottom = zip(*verts)
        emit(top, q)
        emit(q, r)
        emit(bottom, mirror_q)
        emit(mirror_q, r)
        for v, w in zip(verts, verts[1:] + verts[:1]):
            if v[0] == v[4] and w[0] == w[4]:
                rim.append((v, w))
    if len(rim) != rim_count:
        raise ValueError("wrong number of mirror edges")
    for v, w in rim:
        emit(v[:4], w[:4])
    return cells


def tet86(i, j, u, v, wi, wj, wu, wv, hu, hv, hi, hj, *, index=None):
    """Fill a two-color tetrahedron. hu and hv are singleton weights opposite ij."""
    wi, wj, wu, wv, hu, hv, hi, hj = _positive(wi, wj, wu, wv, hu, hv, hi, hj)
    if hu * wv != hv * wu:
        if hi * wj != hj * wi:
            raise ValueError("neither exchange condition holds")
        return tet86(u, v, i, j, wu, wv, wi, wj, hi, hj, hu, hv, index=index)
    # The four lifts are affine chart vertices. Exchanging the last two
    # reflects the tetrahedron. The other two live on the mirror.
    I = _pair(i, i, wi, wi)
    J = _pair(j, j, wj, wj)
    U = _pair(u, v, wu, wv)
    V = _mirror(U)
    upper = _ten(U, I, J, hu / wu, 1, 1)
    upper += _five(I, U, V, hi / wi, 1, 1)
    upper += _five(J, U, V, hj / wj, 1, 1)
    p = _mean((I, J, U, V), (1, 1, 2, 1))
    return _fill(upper, p, 6, index)


def frustum332(X, Y, mu, *, index=None):
    """Fill a frustum with corresponding cyclic caps and actual positive multipliers.

    The even columns have indices 0 and 2. Each lateral half uses the diagonal
    from the even cap corner to the odd column's mirror point.
    """
    if len(X) != 4 or len(Y) != 4 or len(mu) != 4:
        raise ValueError("expected four cap columns")
    mu = _positive(*mu)
    # In the invariant chart (omega + omega J)=1 the lifts are Xhat/(1+mu)
    # and mu*Yhat/(1+mu). At a fixed point the homogeneous scale is 1/2.
    A = tuple(_pair(x, y, 1 / (1 + t), t / (1 + t)) for x, y, t in zip(X, Y, mu))
    M = tuple(_mean((a, _mirror(a)), (1, 1)) for a in A)
    upper = [A]
    for e, w in ((0, 1), (2, 1), (2, 3), (0, 3)):
        upper += _ten(A[e], A[w], M[w], 1 + mu[e], 1 + mu[w], 2)
        upper += _ten(A[e], M[w], M[e], 1 + mu[e], 2, 2)
    p = _mean(A + M, (1,) * 8)
    return _fill(upper, p, 8, index)
