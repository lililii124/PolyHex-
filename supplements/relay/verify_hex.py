"""Exact local geometry and facet incidence checks for VTK HEX8 meshes.

No imports from a mesh generator. Coordinates are integers or Fractions.
With expected=None, the oriented unmatched faces are returned in skin.
These tests alone do not infer a target solid from an arbitrary skin.
"""
from fractions import Fraction
from math import lcm


# Outward cycles. In the first face the first three vertices are 1,0,3,
# so its support test against 4 also tests the positive Jacobian at 0.
_SIDES = (
    (1, 0, 3, 2),
    (4, 5, 6, 7),
    (0, 1, 5, 4),
    (1, 2, 6, 5),
    (2, 3, 7, 6),
    (3, 0, 4, 7),
)
_TESTS = tuple(
    (a, b, c, d, *(j for j in range(8) if j not in (a, b, c, d))) for a, b, c, d in _SIDES
)


def _point(p):
    """Unique positive-denominator homogeneous representative."""
    try:
        x, y, z = p
        a, b, c = x.denominator, y.denominator, z.denominator
        w = lcm(a, b, c)
        return x.numerator * (w // a), y.numerator * (w // b), z.numerator * (w // c), w
    except (AttributeError, TypeError, ValueError, ZeroDivisionError) as exc:
        raise ValueError("expected a triple of exact rational coordinates") from exc


def _plane(a, b, c):
    """Signed 3x3 minors of three homogeneous points."""
    x, y, z, w = a
    u, v, t, s = b
    i, j, k, l = c
    yz, zx, xy = y * t - z * v, z * u - x * t, x * v - y * u
    xw, yw, zw = x * s - w * u, y * s - w * v, z * s - w * t
    return (
        yz * l - yw * k + zw * j,
        zx * l - zw * i + xw * k,
        xy * l - xw * j + yw * i,
        -(yz * i + zx * j + xy * k),
    )


def _rotate(a, b, c, d):
    if a < b and a < c and a < d:
        return a, b, c, d
    if b < c and b < d:
        return b, c, d, a
    if c < d:
        return c, d, a, b
    return d, a, b, c


def _unoriented(f):
    a, b, c, d = _rotate(*f)
    return (a, b, c, d) if b < d else (a, d, c, b)


def _det(a, b, c):
    x, y, z, _ = a
    u, v, t, _ = b
    i, j, k, _ = c
    return x * (v * k - t * j) + y * (t * i - u * k) + z * (u * j - v * i)


def _volume(points, skin):
    """Exact sum of cell volumes by cancelling opposite internal facets.

    Pairwise summation limits the denominator growth of intermediate sums.
    Each directed skin triangle contributes det(a,b,c)/6 in world units.
    """
    sums = []
    for i, j, k, l in skin:
        a, b, c, d = points[i], points[j], points[k], points[l]
        value = Fraction(_det(a, b, c) * d[3] + _det(a, c, d) * b[3], a[3] * b[3] * c[3] * d[3])
        depth = 0
        while depth < len(sums) and sums[depth] is not None:
            value += sums[depth]
            sums[depth] = None
            depth += 1
        if depth == len(sums):
            sums.append(value)
        else:
            sums[depth] = value
    return sum((v for v in sums if v is not None), Fraction()) / 6


def verify(hexes, expected=None, volume=None):
    """Check positive convex HEX8 cells, paired facets and exact total volume.

    expected, if supplied, is an iterable of world-coordinate quadrilaterals
    compared up to rotation and reversal, without merging coplanar seams.
    Return a dictionary with Fraction volume. Raise ValueError on failure.
    Supports one-pass iterables of cells.
    """
    numbers, points, world = {}, [], []
    faces = {}
    paired = count = 0
    for count, cell in enumerate(hexes, 1):
        if len(cell) != 8:
            raise ValueError(f"cell {count-1} does not have eight vertices")
        ids = []
        for p in cell:
            h = _point(p)
            idx = numbers.get(h)
            if idx is None:
                idx = len(points)
                numbers[h] = idx
                points.append(h)
                if expected is None:
                    world.append(tuple(p))
            ids.append(idx)
        if len(set(ids)) != 8:
            raise ValueError(f"cell {count-1} repeats a vertex")
        vs = [points[i] for i in ids]
        for side, (a, b, c, d, e, f, g, h) in enumerate(_TESTS):
            x, y, z, w = _plane(vs[a], vs[b], vs[c])
            i, j, k, l = vs[d]
            if x * i + y * j + z * k + w * l:
                raise ValueError(f"nonplanar side {side} of cell {count-1}")
            # Every side edge is also on a second supporting plane. That
            # plane strictly separates the other two corners from the edge,
            # so all six quadrilaterals have the stated strict cyclic order.
            for v in (e, f, g, h):
                i, j, k, l = vs[v]
                if x * i + y * j + z * k + w * l >= 0:
                    raise ValueError(
                        f"orientation or strict support failure at cell {count-1}, "
                        f"side {side}, corner {v}"
                    )
            loop = _rotate(ids[a], ids[b], ids[c], ids[d])
            key = tuple(sorted(loop))
            if key not in faces:
                faces[key] = loop
            else:
                prev = faces[key]
                if prev is None:
                    raise ValueError(f"third incidence of face {key} at cell {count-1}")
                if prev != (loop[0], loop[3], loop[2], loop[1]):
                    raise ValueError(f"nonopposite face {key} at cell {count-1}")
                faces[key] = None
                paired += 1

    skin = [f for f in faces.values() if f is not None]
    del faces
    if expected is not None:
        unmatched = {_unoriented(f) for f in skin}
        for pos, face in enumerate(expected):
            if len(face) != 4:
                raise ValueError(f"expected face {pos} is not a quadrilateral")
            try:
                ids = tuple(numbers[_point(p)] for p in face)
            except KeyError as exc:
                raise ValueError(f"missing vertex of expected face {pos}") from exc
            key = _unoriented(ids)
            if len(set(ids)) != 4 or key not in unmatched:
                raise ValueError(f"missing, repeated or misordered expected face {pos}")
            unmatched.remove(key)
        if unmatched:
            raise ValueError(f"{len(unmatched)} unexpected boundary faces")
    total = _volume(points, skin)
    if count and total <= 0:
        raise ValueError("nonpositive total volume")
    if volume is not None and total != volume:
        raise ValueError("total volume differs from the prescribed volume")
    report = dict(
        valid=True,
        cells=count,
        vertices=len(points),
        faces=paired + len(skin),
        interior_faces=paired,
        boundary_faces=len(skin),
        volume=total,
        plane_tests=6 * count,
        support_tests=24 * count,
    )
    if expected is None:
        report["skin"] = [tuple(world[i] for i in f) for f in skin]
    return report
