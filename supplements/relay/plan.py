"""Solve local reflection choices by propagating rational ratios on a graph."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict


def assign(links, required=()):
    graph = defaultdict(list)
    for i, j, scale in links:
        graph[i].append((j, scale))
        graph[j].append((i, 1 / scale))
    for node in required:
        graph[node]
    vals = {}
    marked = set()
    for start in graph:
        if start in vals:
            continue
        vals[start] = F(1)
        todo = [start]
        for i in todo:
            for j, scale in graph[i]:
                if j in vals:
                    if vals[i] * scale != vals[j]:
                        return None
                else:
                    vals[j] = vals[i] * scale
                    todo.append(j)
        if any(i in required for i in todo):
            marked.update(todo)
    return vals, marked


def equations(inputs):
    blacks = []
    factors = []
    first = []
    for a, b, c, d, e, f, r, h, k in inputs:
        blacks.append((c, e, k))
        first.extend([(a, d), (c, d), (c, b)])
        factors.extend(
            [
                ((a, f), (a, d), h, ("F", a, b)),
                ((e, f), (c, d), h, ("F", a, b)),
                ((e, b), (c, b), r, ("B", a, b)),
            ]
        )
    return blacks, factors, first


def short_plan(inputs):
    blacks, edges, _ = equations(inputs)
    kv = assign(blacks)
    if kv is None:
        return None
    # Require the multiplier relation on a spanning forest. Defects
    # remain on inconsistent cycle edges, with one local repair each.
    graph = defaultdict(list)
    for u, v, h, w in edges:
        graph[v].append((u, h))
        graph[u].append((v, 1 / h))
    hv = {w: F(1) for u, v, h, w in edges}
    for root in graph:
        if root in hv:
            continue
        queue = [root]
        hv[root] = F(1)
        for i in queue:
            for j, h in graph[i]:
                if j not in hv:
                    hv[j] = hv[i] * h
                    queue.append(j)
    settings = [0 if hv[u] == hv[v] * h else 3 for u, v, h, w in edges]
    return 1194 * len(inputs) + 302 * settings.count(3), settings, kv[0], hv, set()


def evaluate(inputs, modes):
    if 3 in modes:
        r = short_plan(inputs)
        if r and r[1] == modes:
            return r[0], *r[2:]
        return
    blacks, eq, first = equations(inputs)
    kv = assign(blacks)
    if kv is None:
        return
    rel = []
    large = {w for _, _, _, w in eq if w[0] == "B"}
    for (u, v, h, w), d in zip(eq, modes):
        if d == 0:
            rel.append((v, u, h))
            large.add(w)
        elif d == 1:
            rel.append((v, w, h))
            large.add(u)
        else:
            rel.append((u, w, F(1)))
            large.add(v)
    hh = assign(rel, large)
    if hh is None:
        return
    hv, marked = hh
    cost = 0
    for i in range(len(inputs)):
        x, y, z = modes[3 * i : 3 * i + 3]
        cost += 1194 + 84 * ((x != 0) + (y != z))
    for (u, v, h, w), d in zip(eq, modes):
        cost += 100 * (v in marked) + 20 * ((w if d else v) in marked)
    return cost, kv[0], hv, marked


def select(inputs, budget=2):
    best = short_plan(inputs)
    a, b, c = equations(inputs)
    if assign(a) is None:
        return
    for edits in range(budget + 1):
        for ids in combinations(range(len(b)), edits):
            for ds in product((1, 2), repeat=edits):
                settings = [0] * len(b)
                for i, d in zip(ids, ds):
                    settings[i] = d
                hit = evaluate(inputs, settings)
                if hit and (best is None or hit[0] < best[0]):
                    best = (hit[0], settings, *hit[1:])
    return best
