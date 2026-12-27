"""Local reflection construction for a quadrangulated star-shaped polyhedron.

All geometric quantities are rational. One pair is described by two
quadrilateral pyramids and a short chain of reflected triangles. No final
HEX8 array is built in count or random-access mode.
"""
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from collections import Counter
from typing import NamedTuple
import argparse, json

import reflect as R
import plan

ONE = Q(1)
ROOT = Path(__file__).resolve().parent


def need(test, what):
    if not test:
        raise ValueError(what)


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def cross(a, b):
    i, j, k = a
    x, y, z = b
    return j * z - k * y, k * x - i * z, i * y - j * x


def dot(a, b):
    return sum(i * j for i, j in zip(a, b))


def orient(a, b, c, d):
    return dot(cross(sub(b, a), sub(c, a)), sub(d, a))


def avg(points, weights=None):
    if weights is None:
        weights = (ONE,) * len(points)
    s = sum(weights)
    return tuple(sum(a * b for a, b in zip(col, weights)) / s for col in zip(*points))


class Image(NamedTuple):
    p: tuple
    other: tuple
    factor: Q

    def lift(self):
        return R._pair(self.p, self.other, ONE / (1 + self.factor), self.factor / (1 + self.factor))

    def reflected(self):
        return Image(self.other, self.p, ONE / self.factor)


def stationary(p):
    return Image(p, p, ONE)


def paired(p, q, factor):
    need(factor > 0, "reflection factor")
    return Image(p, q, Q(factor))


def comb(points, weights):
    # Affine combination in physical space. The image uses the homogeneous
    # multipliers of the local projective involution.
    u = tuple(w * p.factor for p, w in zip(points, weights))
    return Image(
        avg([v.p for v in points], weights),
        avg([v.other for v in points], u),
        sum(u) / sum(weights),
    )


def middle(p):
    return stationary(avg([p.p, p.other], [ONE, p.factor]))


def ring(a, b):
    return [b] + [(a[i - 1], a[i], b[i], b[i - 1]) for i in range(4)]


def half(s, i, j, hs=ONE, wi=ONE, wj=ONE):
    def v(a, b, c):
        return comb((s, i, j), (a * hs, b * wi, c * wj))

    return ring((s, i, v(0, 1, 1), v(2, 1, 1)), (v(6, 3, 1), v(2, 7, 1), v(2, 5, 3), v(5, 3, 2)))


def mixed(s, i, j, hs=ONE, wi=ONE, wj=ONE, small=False):
    if small:

        def v(a, b, c):
            return comb((s, i, j), (a * hs, b * wi, c * wj))

        return ring((s, i, v(0, 1, 1), j), (v(4, 1, 1), v(1, 2, 1), v(2, 7, 7), v(1, 1, 2)))
    return half(s, i, j, hs, wi, wj) + half(s, j, i, hs, wj, wi)


def fixed(s, i, hs=ONE, wi=ONE):
    return half(s, i, i.reflected(), hs, wi, wi * i.factor)


class Block:
    def __init__(self, kind, faces, pole=None):
        self.kind = kind
        self.upper = faces
        self.pole = pole
        self.rim = sum(
            1 for f in faces for p, q in zip(f, f[1:] + f[:1]) if p.p == p.other and q.p == q.other
        )
        self.count = 4 * len(faces) + self.rim

    def materialize(self, index=None):
        vertices = {p: p.lift() for f in self.upper for p in f}
        top = list(vertices.values())
        terms = top + [R._mirror(v) for v in top]
        # An interior point with positive height, and its reflected twin.
        p = self.pole.lift() if self.pole else R._mean(terms, [2] * len(top) + [1] * len(top))
        return R._fill([tuple(vertices[p] for p in f) for f in self.upper], p, self.rim, index)

    def boundary(self):
        return [tuple(v[k] for v in face) for k in (0, 1) for face in self.upper]


def base_weights(face):
    # w_A A + w_C C = w_B B + w_D D, normalized at w_A = 1.
    a, b, c, d = face
    n = cross(sub(b, a), sub(c, a))
    weights = []
    for i in range(4):
        u, v, w = face[:i] + face[i + 1 :]
        weights.append(dot(n, cross(sub(v, u), sub(w, u))))
    need(orient(a, b, c, d) == 0 and min(weights) > 0, "base must be a strict planar quad")
    return tuple(Q(w) / weights[0] for w in weights)


def window(face, o):
    a, b, c, d = face
    _, wb, wc, wd = base_weights(face)
    x = avg((a, b, o), (2, wb, 1))
    y = avg((a, b, o), (1, 2 * wb, 1))
    return x, y, wb, wc, wd, 3 + wb, 2 + 2 * wb


def end_pyramid(face, o, initial, options):
    """Split ABCDO into a triangular prism, a top pyramid and two tets."""
    a, b, c, d = face
    x, y, wb, wc, wd, wx, wy = window(face, o)
    _, _, b0, c0, d0, _, _ = initial
    ka, kc, h0, h1, h2, small = options
    A, B, O = map(stationary, (a, b, o))
    C, D = paired(c, y, wy / wc), paired(d, x, wx / wd)
    mc, md = middle(C), middle(D)
    # Each of the four blocks has its own involution. These agree on
    # the facets that meet the fixed plane.
    dx = fixed(A, D, ONE, wd)
    cy = fixed(B, C, ONE, wc)
    dxo = fixed(O, D, ONE, wd)
    cyo = mixed(mc, O, C, ONE, ONE, kc * wc / c0, True)
    belt = [(D, C, mc, md)]
    yield Block("prism", [(A, B, C, D)] + dx + cy + belt)
    yield Block("top", belt + dxo + cyo + mixed(D, O, C, h1 * wd / d0, ONE, kc * wc / c0, small[1]))
    yield Block("left", dx + dxo + mixed(D, O, A, h0 * wd / d0, ONE, ka, small[0]))
    yield Block("right", cy + cyo + mixed(B, O, C, h2 * wb / b0, ONE, kc * wc / c0, small[2]))


def route_faces(A, B, O, b0, c0, d0, bweight, options):
    # A,B,O are the transported frame. Their factors encode this step.
    X = comb((A, B, O), (2, bweight, 1))
    Y = comb((A, B, O), (1, 2 * bweight, 1))
    wx, wy = 3 + bweight, 2 + 2 * bweight
    ka, kc, h0, h1, h2, small = options
    return (
        [(A, B, Y, X)]
        + mixed(X, O, A, h0 * wx / d0, ONE, ka, small[0])
        + mixed(B, O, Y, h2 * bweight / b0, ONE, kc * wy / c0, small[2])
        + mixed(X, O, Y, h1 * wx / d0, ONE, kc * wy / c0, small[1])
    )


def two(i, j, u, v, wi=ONE, wj=ONE, wu=ONE, wv=ONE, hi=ONE, hj=ONE, kind="two"):
    # Equal color edges IJ and UV. Exchange U,V. Singleton weights at
    # U,V opposite IJ are wu,wv in this chart.
    I, J = stationary(i), stationary(j)
    U = paired(u, v, wv / wu)
    return Block(kind, mixed(U, I, J, wu, wi, wj) + fixed(I, U, hi, wu) + fixed(J, U, hj, wu))


def three(o, s, a, t, k=ONE, h=ONE):
    # o,s,a form the single-colored base. At (o,a) weights are 1:1,
    # at (s,a) 1:k. Singleton t has weight h over (s,a).
    g = avg((o, s, a))
    yield two(o, s, t, g, hi=ONE, hj=ONE / k, kind="fan0")
    yield two(t, g, o, a, kind="fan1")
    yield two(t, g, s, a, wu=ONE / k, wv=ONE, hi=h / k, hj=ONE / k, kind="fan2")


def mono(U, W, wu, ww, full):
    if not full:
        return mixed(middle(U), U, W, ONE, wu, ww, True)
    g = comb((U, U.reflected(), W), (wu, wu * U.factor, ww))
    return fixed(g, U, ONE, wu) + mixed(g, U, W, ONE, wu, ww)


def one_three(o, s, x, y, k, heights, mode, full, small):
    points = (o, s, x)
    weights = (ONE, ONE, k)
    i, j, w = ((0, 1, 2), (0, 2, 1), (1, 2, 0))[mode]
    U = paired(points[i], points[j], weights[j] / weights[i])
    W = stationary(points[w])
    Y = stationary(y)
    # heights indexed by the omitted black vertex
    need(heights[i] == heights[j], "inconsistent singleton weights")
    boundary = (
        mono(U, W, weights[i], weights[w], full)
        + fixed(Y, U, heights[w], weights[i])
        + mixed(Y, U, W, heights[j], weights[i], weights[w], small)
    )
    return Block("direct", boundary)


def transport(a, b, o, s, rho, wall, ka, bos, full):
    r = avg((a, b, o, s))
    q = avg((a, b, o, r))
    A, O, S = map(stationary, (a, o, s))

    def bridge(u, v, H, w):
        U = paired(u, v, w)
        skin = wall(A, U, H)
        return Block("transfer", skin + fixed(A, U) + fixed(H, U))

    # The same reflection trick across AOQ replaces two consecutive
    # passages. Its wall triangles are exchanged, allowing five quads.
    BP = paired(b, r, ONE)
    Q0 = stationary(q)
    outer = wall(A, BP, O)
    upper = outer + mixed(A, BP, Q0, small=True) + mixed(O, BP, Q0, small=True)
    yield Block("pass", upper, comb((BP, A, Q0, O), (ONE, 3, 3, 3)))
    U = paired(o, s, ONE)
    V = stationary(r)
    shell = wall(A, V, U)
    yield Block("turn", shell + fixed(V, U) + mono(U, A, ONE, ka, full))
    yield bridge(r, b, S, rho)
    # Unused tetrahedra after the two stellar subdivisions.
    yield two(r, b, o, s, ONE, rho, hj=bos, kind="residual")
    # The two tetrahedra on BQR have a nonconvex union. Each half
    # separately is convex. The involution fixes B,Q,R and exchanges
    # A and O, because 4Q=A+B+O+R. Use a pole near the common base.
    T = paired(a, o, ONE)
    B, Q0, V = map(stationary, (b, q, r))
    pole = comb((T, B, Q0, V), (ONE, 3, 3, 3))
    yield Block(
        "fold",
        mixed(T, B, Q0, small=True) + mixed(T, Q0, V, small=True) + mixed(T, V, B, ONE, ONE, rho),
        pole,
    )


def repair(o, s, x, y, k, h):
    # Use the same frame change on a single short triangle, preserving
    # its split edge. No extra subdivision on any of the four faces.
    target, source, side = h

    def wall(A, B, H):
        return mixed(B, H, A, source, ONE, k, True)

    yield from transport(x, y, o, s, target / source, wall, k, side, False)


def pair_blocks(left, right, o, choice=None):
    # The input cycles start at the black then white shared vertices.
    a, b, c, d = left
    a1, b1, e, f = right
    need(a == a1 and b == b1, "matching edge")
    s = avg((*right, o))
    initial = window(left, o)
    _, _, b0, c0, d0, _, _ = initial
    _, _, b1, c1, d1, _, _ = window(right, s)
    rho = b1 / b0
    if choice is None:
        options = (ONE, ONE, ONE, ONE, ONE, (False,) * 3)
        full = True
        bos = ONE
    else:
        options, modes, targets, bos = choice
        full = modes[0] not in (0, 3)
    A, O, S = map(stationary, (a, o, s))
    yield from end_pyramid(left, o, initial, options)
    yield from end_pyramid(right, s, initial, options)

    def opening(A, B, H):
        return route_faces(A, B, H, b0, c0, d0, b0, options)

    yield from transport(a, b, o, s, rho, opening, options[0], bos, full)
    if choice is None:
        yield from three(o, s, a, f, ONE, d1 / d0)
        yield from three(o, s, e, f, c1 / c0, d1 / d0)
        yield from three(o, s, e, b, c1 / c0, rho)
    else:
        for j, (v, w) in enumerate(((a, f), (e, f), (e, b))):
            k, heights, small = targets[j]
            if modes[j] == 3:
                yield from repair(o, s, v, w, k, heights)
                continue
            yield one_three(
                o,
                s,
                v,
                w,
                k,
                heights,
                modes[j],
                full if j == 0 else (modes[1] % 3) != (modes[2] % 3),
                small,
            )


def matching(faces):
    # Exact matching for small examples. The geometric construction accepts
    # any valid adjacent perfect matching and either bipartite coloring.
    @lru_cache(maxsize=4096)
    def solve(rem):
        if not rem:
            return []
        i = rem[0]
        for j in rem[1:]:
            both = set(faces[i]) & set(faces[j])
            if len(both) != 2:
                continue
            tail = solve(tuple(v for v in rem if v not in (i, j)))
            if tail is not None:
                return [(i, j)] + tail

    sol = solve(tuple(range(len(faces))))
    need(sol is not None, "no perfect matching")
    return sol


def strict_center(xyz, faces, initial):
    # Intersect the closed inward half-spaces. For a bounded embedded
    # solid with strict kernel, the average of all extreme points is strict.
    supports = set()
    for f in faces:
        a, b, c = (xyz[i] for i in f[:3])
        n = cross(sub(b, a), sub(c, a))
        scale = abs(next(t for t in n if t))
        n = tuple(Q(t) / scale for t in n)
        supports.add((n, dot(n, a)))
    if all(dot(n, initial) < d for n, d in supports):
        return initial
    pts = set()
    for (a, x), (b, y), (c, z) in combinations(sorted(supports), 3):
        det = dot(a, cross(b, c))
        if not det:
            continue
        p = tuple(
            (x * i + y * j + z * k) / det for i, j, k in zip(cross(b, c), cross(c, a), cross(a, b))
        )
        if all(dot(n, p) <= d for n, d in supports):
            pts.add(p)
    need(pts, "empty kernel")
    return avg(list(pts))


def coordinates(data):
    need(
        all(type(v) in (int, str, Q) for p in data["points"] for v in p), "exact rationals required"
    )
    xyz = [tuple(map(Q, p)) for p in data["points"]]
    faces = data["boundary"]
    need(not data.get("locked"), "this construction does not discard interior locks")
    need(6 <= len(faces) <= 60 and len(faces) % 2 == 0, "small even boundary required")
    need(all(len(p) == 3 for p in xyz) and len(set(xyz)) == len(xyz), "distinct points")
    for face in faces:
        need(
            len(face) == len(set(face)) == 4
            and all(type(i) is int and 0 <= i < len(xyz) for i in face),
            "quad indices",
        )
        base_weights(tuple(xyz[i] for i in face))
    edges = Counter((a, b) for f in faces for a, b in zip(f, f[1:] + f[:1]))
    need(all(n == 1 and edges[b, a] == 1 for (a, b), n in edges.items()), "oriented surface")
    graph = {i: set() for i, j in edges}
    for i, j in edges:
        graph[i].add(j)
    colors = {min(graph): 0}
    stack = list(colors)
    while stack:
        i = stack.pop()
        for j in graph[i]:
            if j not in colors:
                colors[j] = 1 - colors[i]
                stack.append(j)
            need(colors[i] != colors[j], "bipartite boundary required")
    need(len(colors) == len(graph), "connected boundary required")
    if data.get("swap_colors"):
        colors = {i: 1 - v for i, v in colors.items()}
    o = (
        tuple(map(Q, data["kernel"]))
        if "kernel" in data
        else strict_center(xyz, faces, avg([xyz[i] for i in graph]))
    )
    need(len(o) == 3, "kernel coordinates")
    for face in faces:
        pts = tuple(xyz[i] for i in face)
        need(orient(*pts[:3], o) < 0, "strict interior kernel required")
    pairs = matching(faces)
    return xyz, faces, colors, o, pairs


def cycles(f, g, colors, xyz):
    a, b = sorted(set(f) & set(g), key=colors.get)

    def reorder(v):
        i = v.index(a)
        st = 1 if v[(i + 1) % 4] == b else -1
        need(v[(i + st) % 4] == b, "common edge required")
        return tuple(xyz[v[(i + st * j) % 4]] for j in range(4))

    return reorder(f), reorder(g)


def inputs(x, faces, colors, pairs):
    ans = []
    for i, j in pairs:
        left, right = cycles(faces[i], faces[j], colors, x)
        a, b, c, d = map(x.index, left)
        _, _, e, f = map(x.index, right)
        _, B, C, D = base_weights(left)
        _, Z, W, V = base_weights(right)
        ans.append((a, b, c, d, e, f, Z / B, V / D, W / C))
    return ans


def choices(rows, modes):
    solution = plan.evaluate(rows, modes)
    need(solution is not None, "the requested reflection choices are incompatible")
    _, kv, hv, marked = solution
    _, eq, _ = plan.equations(rows)
    for n, (a, b, c, d, e, f, r, h, k) in enumerate(rows):
        row = eq[n * 3 : n * 3 + 3]
        m = modes[n * 3 : n * 3 + 3]
        need(len(m) == 3 and all(u in (0, 1, 2, 3) for u in m), "mode count")
        opts = (
            kv.get(a, ONE),
            kv[c],
            *(hv[v] for _, v, _, _ in row),
            tuple(v not in marked for _, v, _, _ in row),
        )
        targets = []
        for (u, v, t, w), mode in zip(row, m):
            targets.append(
                (kv.get(u[0], ONE), (t * hv[v], hv[u], hv[w]), (w if mode else v) not in marked)
            )
        yield opts, m, targets, hv["B", a, b]


def design(data):
    x, faces, colors, o, pairs = coordinates(data)
    if "pairs" in data:
        pairs = data["pairs"]
        need(
            all(len(t) == 2 for t in pairs)
            and sorted(j for t in pairs for j in t) == list(range(len(faces))),
            "pair list",
        )
    rows = inputs(x, faces, colors, pairs)
    if "modes" in data:
        need(len(data["modes"]) == 3 * len(pairs), "mode count")
        return pairs, list(choices(rows, data["modes"]))
    return pairs, [None] * len(pairs)


def build(data):
    x, faces, colors, o, _ = coordinates(data)
    pairs, steps = design(data)
    if "axis" in data:
        import axis

        need(
            not data.get("relay") and "modes" not in data and "simple" not in data,
            "incompatible recipe",
        )
        yield from axis.build(x, faces, colors, o, pairs, data["axis"])
        return
    if data.get("relay"):
        import relay

        need("modes" not in data, "a relay plan does not take fixed modes")
        yield from relay.build(x, faces, colors, o, pairs, data.get("simple", False))
        return
    for (i, j), item in zip(pairs, steps):
        yield from pair_blocks(*cycles(faces[i], faces[j], colors, x), o, item)


def cell(data, index):
    if type(index) != int or index < 0:
        raise IndexError(index)
    for b in build(data):
        if index < b.count:
            return b.materialize(index)
        index -= b.count
    raise IndexError(index)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, default=ROOT / "warped.json")
    parser.add_argument("--cell", type=int)
    args = parser.parse_args()
    data = json.loads(args.file.read_bytes())
    if args.cell is None:
        print(json.dumps(dict(pairs=design(data)[0], cells=sum(b.count for b in build(data)))))
    else:
        from verify_hex import verify

        points = cell(data, args.cell)
        print(json.dumps(dict(index=args.cell, points=points, check=verify([points])), default=str))
