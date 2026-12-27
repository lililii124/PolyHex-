"""Replay the lower certificate for the fixed two-end construction on warped.json.

Independent of the mesh generator and its graph code. The lower bound applies
only to the specified menu of local templates, not to arbitrary hex meshes.
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations
from math import prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent


def require(ok):
    if not ok:
        raise ValueError("invalid family certificate")


def edge(a, b):
    return min(a, b), max(a, b)


def trace(face, a, b, pts):
    i = face.index(a)
    step = 1 if face[(i + 1) % 4] == b else -1
    u, v, c, d = (face[(i + j * step) % 4] for j in range(4))
    require((u, v) == (a, b))

    # Solve A + w C = t B + z D in a nondegenerate coordinate projection.
    def det(p, q, r):
        return (pts[q][x] - pts[p][x]) * (pts[r][y] - pts[p][y]) - (pts[q][y] - pts[p][y]) * (
            pts[r][x] - pts[p][x]
        )

    for x, y in combinations(range(3), 2):
        s = det(b, c, d)
        if not s:
            continue
        t, w, z = det(a, c, d) / s, det(a, b, d) / s, det(a, b, c) / s
        require(min(t, w, z) > 0 and 1 + w == t + z)
        require(all(pts[a][j] + w * pts[c][j] == t * pts[b][j] + z * pts[d][j] for j in range(3)))
        return c, d, t, z
    raise ValueError("flat projection")


def cycle(arrows):
    incident = defaultdict(list)
    for i, (a, b, r) in enumerate(arrows, 1):
        incident[a].append((i, b, r))
        incident[b].append((-i, a, 1 / r))
    require(all(len(v) == 2 for v in incident.values()))
    used = set()
    for start in sorted(incident):
        if start in used:
            continue
        steps = []
        multipliers = []
        cur = start
        prev = 0
        while cur not in used:
            used.add(cur)
            signed, nxt, factor = next(t for t in incident[cur] if t[0] != -prev)
            steps.append(signed)
            multipliers.append(factor)
            prev, cur = signed, nxt
        require(cur == start and len(steps) >= 2)
        product = prod(multipliers)
        if product != 1:
            return dict(start=start, rows=steps, factors=multipliers, product=product)
    raise ValueError("all products close")


def certificate():
    inp = json.loads((ROOT / "warped.json").read_bytes())
    pts = [tuple(map(Q, p)) for p in inp["points"]]
    faces = inp["boundary"]
    adj = defaultdict(list)
    for i, f in enumerate(faces):
        for a, b in zip(f, f[1:] + f[:1]):
            adj[edge(a, b)].append(i)
    require(len(adj) == 20 and all(len(s) == 2 for s in adj.values()))
    colors = {0: 0}
    for _ in pts:
        for a, b in adj:
            if a in colors:
                colors[b] = 1 - colors[a]
            if b in colors:
                colors[a] = 1 - colors[b]
    require(len(colors) == 12 and all(colors[a] != colors[b] for a, b in adj))
    trials = []
    for chosen in combinations(sorted(adj), 5):
        pairs = sorted(tuple(adj[q]) for q in chosen)
        if len(set(sum(pairs, ()))) != 10:
            continue
        for black in [0, 1]:
            arrows = []
            ratios = []
            for i, j in pairs:
                a, b = sorted(set(faces[i]) & set(faces[j]), key=lambda v: colors[v] != black)
                c, d, t, z = trace(faces[i], a, b, pts)
                e, f, T, Z = trace(faces[j], a, b, pts)
                require(T != t)
                ratios.append(T / t)
                arrows.extend(
                    [
                        (edge(a, d), edge(a, f), Z / z),
                        (edge(c, d), edge(e, f), Z / z),
                        (edge(c, b), edge(e, b), T / t),
                    ]
                )
            trials.append(
                dict(pairs=pairs, swap_colors=bool(black), rho=ratios, cycle=cycle(arrows))
            )
    require(len(trials) == 40)
    base = 5 * (2 * (54 + 68 + 66 + 64) + 102 + 80 + 108 + 110 + 86 + 3 * 64)
    penalty = min(138 - 66, 2 * 118 - 64)
    compact_base = 5 * (2 * 164 + 102 + 80 + 110 + 170)
    compact_extra = min(238 - 164, 634 + 172 - 462)
    return dict(
        colored_matchings=len(trials),
        base=base,
        minimum_extra=penalty,
        family_lower_bound=base + penalty,
        axis_base=compact_base,
        axis_minimum_extra=compact_extra,
        axis_family_lower_bound=compact_base + compact_extra,
        trials=trials,
    )


if __name__ == "__main__":
    print(json.dumps(certificate(), default=str, indent=2))
