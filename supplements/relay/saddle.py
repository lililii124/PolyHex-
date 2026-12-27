"""Two reflected pieces with independent singleton weights on a tetrahedron."""
from fractions import Fraction as F
import prism
import reflect as R


def v8(x, y, z):
    return F(x, 8), F(y, 8), F(z, 8)


I, J, U, V = v8(8, 0, 0), v8(-8, 0, 0), v8(0, 8, 8), v8(0, -8, 8)
K, O, L, M, W, Z = (
    v8(*t) for t in [(5, 0, 2), (0, 0, 7), (0, 2, 6), (0, 5, 6), (2, 2, 4), (2, 3, 4)]
)
SECTOR = ((K, O, L, W), (M, U, I, Z), (I, K, W, Z), (L, M, Z, W))


def reflected(x, axis):
    return tuple(-h if j == axis else h for j, h in enumerate(x))


class Saddle:
    def __init__(self, kind, points, h, axis, faces, pole):
        self.kind = kind
        self.rim = 6 if axis == 1 else 8
        self.count = 4 * len(faces) + self.rim

        def image(v):
            x, y, z = v
            t = tuple(a * b / 2 for a, b in zip((1 - z + x, 1 - z - x, z + y, z - y), h))
            return prism.avg(points, t), sum(t)

        def lift(v):
            p, s = image(v)
            m, t = image(reflected(v, axis))
            return R._pair(p, m, s, t)

        self.verts = {v: lift(v) for q in faces for v in q}
        self.upper = [tuple(self.verts[v] for v in q) for q in faces]
        self.pole = lift(pole)

    def materialize(self, index=None):
        return R._fill(self.upper, self.pole, self.rim, index)

    def boundary(self):
        return [tuple(R._world(v[k : k + 4]) for v in q) for k in (0, 4) for q in self.upper]


def saddle(
    i,
    j,
    u,
    v,
    wi=1,
    wj=1,
    wu=1,
    wv=1,
    hu=1,
    hv=1,
    hi=1,
    hj=1,
    small_ij=True,
    small_uv=True,
    kind="saddle",
):
    pts = (i, j, u, v)
    wi, wj, wu, wv, hu, hv, hi, hj = R._positive(wi, wj, wu, wv, hu, hv, hi, hj)
    h = (hi, hj, hu, hv)
    ti, tj, tu, tv = map(prism.stationary, (I, J, U, V))
    yield from join(
        pts,
        h,
        prism.mixed(tu, ti, tj, F(1), wi / hi, wj / hj, small_ij),
        prism.mixed(ti, tu, tv, F(1), wu / hu, wv / hv, small_uv),
        kind,
    )


def join(pts, h, first, second, kind="saddle"):
    for axis, patch in ((1, first), (0, second)):
        upper = [tuple(v.p for v in q) for q in patch]
        upper.extend(SECTOR)
        upper.extend(tuple(reflected(v, 1 - axis) for v in q) for q in SECTOR)
        pole = (F(0), F(1, 128), F(1, 8)) if axis == 1 else (F(1, 128), F(0), F(15, 16))
        yield Saddle(kind + str(axis), pts, h, axis, upper, pole)
