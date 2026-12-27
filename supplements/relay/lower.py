"""Exact finite checks for Lower.md. Standard Python library only.

Run python -B lower.py [path/to/warped.json]. Without an argument the
twelve points and ten faces displayed here are used directly.
No enumeration of interior coordinates or candidate meshes is required.
"""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

VERTICES = (
    (-5, 6, -2),
    (1, 4, -2),
    (5, -6, -2),
    (-1, -4, -2),
    (-8, -11, 2),
    (1, -10, 2),
    (8, 11, 2),
    (-1, 10, 2),
    (13, -13, -1),
    (-13, -13, 1),
    (13, 13, 1),
    (-13, 13, -1),
)
FACES = (
    (0, 1, 2, 3),
    (4, 5, 6, 7),
    (3, 2, 8, 9),
    (2, 1, 10, 8),
    (1, 0, 11, 10),
    (0, 3, 9, 11),
    (9, 8, 5, 4),
    (8, 10, 6, 5),
    (10, 11, 7, 6),
    (11, 9, 4, 7),
)
B, M, T = (2, 1, 0, 3), (8, 10, 11, 9), (5, 6, 7, 4)


def check(condition, description):
    if not condition:
        raise ValueError(description)


def det(a, b, c, d):
    p = VERTICES[a]
    (x, y, z), (u, v, w), (r, s, t) = [[q - h for q, h in zip(VERTICES[j], p)] for j in (b, c, d)]
    return x * (v * t - w * s) + y * (w * r - u * t) + z * (u * s - v * r)


def dependencies():
    rows = []
    for face in FACES:
        row = [Q(0)] * 12
        for i in range(4):
            tri = face[i:] + face[:i]
            signs = [det(*tri[:3], j) for j in range(12)]
            check(signs[tri[3]] == 0, "face planarity")
            check(
                all(s < 0 for j, s in enumerate(signs) if j not in face),
                "strict convexity and prescribed cyclic order",
            )
        pole = next(j for j in range(12) if j not in face)
        for i, v in enumerate(face):
            triple = face[:i] + face[i + 1 :]
            row[v] = Q((-1) ** i * det(*triple, pole))
        check(all(row[v] for v in face), "strict face relation")
        check(
            sum(row) == 0
            and all(sum(x * p[k] for x, p in zip(row, VERTICES)) == 0 for k in range(3)),
            "affine dependence",
        )
        rows.append(row)
    pivot = 0
    for j in range(12):
        h = next((i for i in range(pivot, len(rows)) if rows[i][j]), None)
        if h is None:
            continue
        rows[pivot], rows[h] = rows[h], rows[pivot]
        for i in range(pivot + 1, len(rows)):
            w = rows[i][j] / rows[pivot][j]
            rows[i] = [a - w * b for a, b in zip(rows[i], rows[pivot])]
        pivot += 1
    check(pivot == 8, "dimension of the facewise affine function space")
    return pivot


def cycle(A, C):
    # x_i = coefficient of M_i divided by coefficient of C_i
    # after quotienting out A_i and A_j. The mixed M_i M_j term vanishes.
    r, s = Q(1), Q(0)
    steps, partial = [], []
    for i in range(4):
        j = (i + 1) % 4

        def bracket(a, b):
            return det(A[i], A[j], a, b)

        check(bracket(M[i], M[j]) == 0, "side planarity")
        denominator = bracket(C[i], M[j])
        check(denominator != 0, "well-defined transition")
        u = Q(-bracket(M[i], C[j]), denominator)
        v = Q(-bracket(C[i], C[j]), denominator)
        partial.append((r, s))
        steps.append((u, v))
        r, s = u * r, u * s + v
    check(r != 1, "unique fixed point")
    fixed = s / (1 - r)
    answer = [a * fixed + b for a, b in partial]
    check(
        all(u * answer[i] + v == answer[(i + 1) % 4] for i, (u, v) in enumerate(steps)),
        "cyclic recurrence",
    )
    return dict(steps=steps, composition=[r, s], values=answer)


def run(path=None):
    if path is not None:
        model = json.loads(Path(path).read_bytes())
        check(tuple(tuple(map(Q, p)) for p in model["points"]) == VERTICES, "vertex data mismatch")
        check(tuple(tuple(q) for q in model["boundary"]) == FACES, "oriented boundary mismatch")
    rank = dependencies()
    check(det(*M) == 2704, "nonplanar waist")
    caps = [[det(B[i], B[(i + 1) % 4], T[j], T[(j + 1) % 4]) for j in range(4)] for i in range(4)]
    check(all(z for row in caps for z in row), "cap-edge planes")
    for i in range(4):
        col = [B[i], M[i], T[i]]
        check(all(det(*col, j) for j in range(12) if j not in col), "column plane")
    r, s = cycle(B, T), cycle(T, B)
    check(
        all(a * b != 0 and 1 + 1 / a + 1 / b == 0 for a, b in zip(r["values"], s["values"])),
        "infinite intersection",
    )
    return dict(
        waist=det(*M),
        face_relation_rank=rank,
        strict_support_checks=4 * 10 * 8,
        column_exclusions=4 * 9,
        cap_determinants=caps,
        r=r,
        s=s,
    )


if __name__ == "__main__":
    print(json.dumps(run(*sys.argv[1:]), default=str, indent=2))
