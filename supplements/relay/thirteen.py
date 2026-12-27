"""Optional finite exclusion of thirteen cells for the data in Lower.md.

Only necessary conditions are used. Unknown vertex symbols carry no
metric information. See Thirteen.md for the completeness argument.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from lower import B, M, T, FACES, check, det, run

# Local outward cycles for a positively ordered cube.
SIDES = ((3, 0, 4, 7), (1, 2, 6, 5), (0, 1, 5, 4), (2, 3, 7, 6), (0, 3, 2, 1), (4, 5, 6, 7))
LOCAL_EDGES = {frozenset((f[i - 1], f[i])) for f in SIDES for i in range(4)}
LOCAL_FACES = tuple(map(frozenset, SIDES))
OPPOSITE = (6, 7, 4, 5, 2, 3, 0, 1)
WHITE = (0, 2, 5, 7)
BLACK = (1, 3, 4, 6)
EVEN = B[::2] + M[1::2] + T[::2]
ODD = B[1::2] + M[::2] + T[1::2]
N = 12
ORIGINAL = frozenset(range(12))
COLS = tuple(map(frozenset, zip(B, M, T)))


def cycle(face):
    return min(face[i:] + face[:i] for i in range(4))


@lru_cache(None)
def reverse(face):
    return cycle(face[::-1])


BOUNDARY = {cycle(f): i for i, f in enumerate(FACES)}
EDGE = {frozenset((q[i - 1], q[i])) for q in FACES for i in range(4)}
DIAG = {frozenset((q[i], q[i + 2])): k for k, q in enumerate(FACES) for i in (0, 1)}
SIDES_AT = []
for i in range(4):
    l = {B[i], B[i - 1], M[i], M[i - 1]}
    u = {T[i], T[i - 1], M[i], M[i - 1]}
    SIDES_AT.append(tuple(j for j, q in enumerate(FACES) if set(q) in (l, u)))


def even_permutation(p):
    return sum(a > b for a, b in combinations(p, 2)) % 2 == 0


ROTATIONS = []
for perm in permutations(WHITE):
    if not even_permutation(perm):
        continue
    p = [None] * 8
    for a, b in zip(WHITE, perm):
        p[a] = b
        p[OPPOSITE[a]] = OPPOSITE[b]
    ROTATIONS.append(tuple(p))
check(
    len(ROTATIONS) == 12
    and all(
        {cycle(tuple(p[i] for i in f)) for f in SIDES} == {cycle(f) for f in SIDES}
        for p in ROTATIONS
    ),
    "rotation group",
)


def supports(face, values, relaxed):
    pts = [j for j in face if j != N]
    if len(pts) < 3:
        return True
    if len(pts) == 4 and det(*pts):
        return False
    if relaxed:
        return all(det(*pts[:3], v) <= 0 for v in values - set(pts))
    return all(det(*pts[:3], v) < 0 for v in values - set(pts))


def classify(relaxed=False):
    rep = {}
    for i, j in product(range(5), repeat=2):
        for a, b in product(combinations(EVEN, i), combinations(ODD, j)):
            values = set(a + b)
            prescribed = {k for d, k in DIAG.items() if d <= values}
            if any(not set(FACES[k]) <= values for k in prescribed):
                continue
            if len(prescribed) > 1 and (tuple(sorted(prescribed)) not in SIDES_AT or i + j != 6):
                continue
            va = a + (N,) * (4 - i)
            vb = b + (N,) * (4 - j)
            # Two representatives suffice for white positions modulo A4.
            possibilities = {va, va[:2] + va[2:][::-1]}
            for x, y in product(possibilities, set(permutations(vb))):
                w = [N] * 8
                for slot, v in zip(WHITE + BLACK, x + y):
                    w[slot] = v
                if any(frozenset((w[h], w[OPPOSITE[h]])) in EDGE for h in WHITE):
                    continue
                faces = tuple(sorted(cycle(tuple(w[t] for t in f)) for f in SIDES))
                if {BOUNDARY[f] for f in faces if f in BOUNDARY} != prescribed:
                    continue
                if not all(supports(f, values, relaxed) for f in faces):
                    continue
                canonical = min(tuple(w[h] for h in p) for p in ROTATIONS)
                check(rep.setdefault(faces, canonical) == canonical, "ambiguous projection")
    return rep


@lru_cache(None)
def known(f):
    return frozenset(f) - {N}


@lru_cache(None)
def vertices(s):
    return frozenset().union(*map(known, s))


@lru_cache(None)
def owned(s):
    return tuple(sorted(BOUNDARY[f] for f in s if f in BOUNDARY))


@lru_cache(None)
def distance(s, u, v):
    for f in s:
        if u in f and v in f:
            k = abs(f.index(u) - f.index(v))
            return min(k, 4 - k)
    return 3


def hall(cells):
    # Distinct facets of a cell need distinct opposite neighbors.
    choices = defaultdict(set)
    for i, j in combinations(range(len(cells)), 2):
        a, b = cells[i], cells[j]
        w = vertices(a) & vertices(b)
        forced = len(w) >= 3
        if len(w) == 2:
            u, v = w
            r = distance(a, u, v)
            if r != distance(b, u, v) or r == 3:
                return False
            forced = r == 2
        possible = [
            h for h, f in enumerate(a) if f not in BOUNDARY and known(f) == w and reverse(f) in b
        ]
        if not possible:
            if forced:
                return False
            continue
        for h in possible:
            choices[i, h].add(j)
        for h, f in enumerate(b):
            if f not in BOUNDARY and known(f) == w and reverse(f) in a:
                choices[j, h].add(i)
    for i, s in enumerate(cells):
        req = [choices[i, k] for k, f in enumerate(s) if f not in BOUNDARY]
        for k in range(1, len(req) + 1):
            if any(len(set().union(*part)) < k for part in combinations(req, k)):
                return False
    return True


def projections(rep):
    inside = sorted(c for c in rep if not owned(c))
    owners = defaultdict(list)
    for c in rep:
        owners[owned(c)].append(c)
    # Signed sums for distinct reverse cycles. Parity for self-reverse cycles.
    fs = {f for c in rep for f in c if f not in BOUNDARY}
    order = {q: k for k, q in enumerate(sorted(q for q in fs if q < reverse(q)))}
    parity = {q: k for k, q in enumerate(sorted(q for q in fs if q == reverse(q)))}

    @lru_cache(None)
    def signature(s):
        x, y = 0, 0
        for f in s:
            if f in BOUNDARY:
                continue
            g = reverse(f)
            if f == g:
                y ^= 1 << parity[f]
            else:
                x += (1 if f < g else -1) << (8 * order[min(f, g)])
        return x, y

    def total(cells):
        x, y = 0, 0
        for s in cells:
            a, b = signature(s)
            x += a
            y ^= b
        return x, y

    maps = []
    for n in range(3):
        tab = defaultdict(list)
        for ids in combinations_with_replacement(range(len(inside)), n):
            tab[total(inside[i] for i in ids)].append(ids)
        maps.append(tab)
    for k in range(4):
        for paired in combinations(range(4), k):
            # Index i denotes the paired edge between columns i-1 and i.
            ends = [i for i in range(4) if (i in paired) != ((i + 1) % 4 in paired)]
            active = {i for i in range(4) if i in paired or (i + 1) % 4 in paired}
            touched = set().union(*(COLS[i] for i in active))
            covered = set().union(*(set(SIDES_AT[i]) for i in paired))
            requirements = [SIDES_AT[i] for i in paired]
            requirements.extend((k,) for k in range(10) if k not in covered)
            pools = [owners[t] for t in requirements]
            pools.extend([s for s in inside if COLS[i] <= vertices(s)] for i in ends)
            if len(pools) > 13:
                continue
            n = 13 - len(pools)
            check(0 <= n <= 4, "unaccounted interior cells")
            needed = {p for i in ends for p in (B[i], T[i])}
            first, second = maps[n // 2], maps[n - n // 2]
            answers = set()
            for base in product(*pools):
                if any(
                    (vertices(s) - set(FACES[owned(s)[0]])) & touched
                    for s in base
                    if owned(s) in ((0,), (1,))
                ):
                    continue
                tx, ty = total(base)
                for (x, y), left in first.items():
                    right = second.get((-tx - x, ty ^ y))
                    if not right:
                        continue
                    for a, b in product(left, right):
                        if a and b and a[-1] > b[0]:
                            continue
                        extra = tuple(inside[i] for i in a + b)
                        if not needed <= set().union(*map(vertices, extra)):
                            continue
                        if any(COLS[i] <= vertices(s) for i in active for s in extra):
                            continue
                        p = tuple(sorted(base + extra))
                        if hall(p):
                            answers.add(p)
            for p in sorted(answers):
                yield paired, p


def valid_contacts(labels, sets):
    for i, j in combinations(range(len(labels)), 2):
        common = sets[i] & sets[j]
        if len(common) < 2:
            continue
        if len(common) > 4:
            return False
        a, b = [frozenset(labels[k].index(v) for v in common) for k in (i, j)]
        if not all(any(q <= f for f in LOCAL_FACES) for q in (a, b)):
            return False
        if len(common) == 2 and (a in LOCAL_EDGES) != (b in LOCAL_EDGES):
            return False
    return True


def can_glue(rep, p, stats):
    # Distinct unknowns are provisional. Only face matches identify them.
    initial = tuple(
        tuple(x if x != N else 12 + 8 * i + j for j, x in enumerate(rep[s]))
        for i, s in enumerate(p)
    )
    available = frozenset(
        (i, k)
        for i, s in enumerate(p)
        for k, f in enumerate(SIDES)
        if cycle(tuple(rep[s][t] for t in f)) not in BOUNDARY
    )

    def possible(i, k, L, S, R):
        f = tuple(L[i][t] for t in SIDES[k])
        w = set(f) & ORIGINAL
        for j, m in sorted(R):
            if j == i:
                continue
            g = tuple(L[j][t] for t in SIDES[m][::-1])
            if not S[i] & S[j] <= set(f) & set(g) or w != set(g) & ORIGINAL:
                continue
            for phase in range(4):
                h = g[phase:] + g[:phase]
                if any(
                    x != y and (x in ORIGINAL or y in ORIGINAL or x in S[j] or y in S[i])
                    for x, y in zip(f, h)
                ):
                    continue
                yield j, m, {y: x for x, y in zip(f, h) if x != y}

    def search(labels, remaining):
        stats["matching_nodes"] += 1
        sets = [set(row) for row in labels]
        if any(len(s) != 8 for s in sets) or not valid_contacts(labels, sets):
            return False
        if not remaining:
            return True
        best = None
        for i, k in sorted(remaining):
            partners = list(possible(i, k, labels, sets, remaining))
            if not partners:
                return False
            if best is None or len(partners) < len(best[2]):
                best = i, k, partners
                if len(partners) == 1:
                    break
        i, k, partners = best
        for j, m, relation in partners:
            nxt = tuple(tuple(relation.get(x, x) for x in row) for row in labels)
            if search(nxt, remaining - {(i, k), (j, m)}):
                return True
        return False

    return search(initial, available)


def certificate():
    run()
    rep = classify()
    check(rep == classify(relaxed=True), "new signature under weak sign tests")
    stats = dict(
        signatures=len(rep),
        by_k=[0, 0, 0, 0],
        interior_shortage=0,
        recurrence=0,
        matching_exclusions=0,
        matching_nodes=0,
    )
    for paired, p in projections(rep):
        k = len(paired)
        stats["by_k"][k] += 1
        # Three interior cells with no exterior vertices require at least
        # twelve contacts outside their group, but only ten are available.
        if k == 0 and all(not vertices(s) for s in p if not owned(s)):
            stats["interior_shortage"] += 1
            continue
        # Every cap edge above or below a paired edge has just the two
        # incident boundary owners. The missing step is forced by the caps.
        if k == 3 and all(
            sum({row[i - 1], row[i]} <= vertices(s) for s in p) == 2
            for row in (B, T)
            for i in paired
        ):
            stats["recurrence"] += 1
            continue
        check(not can_glue(rep, p, stats), "surviving thirteen-cell pattern")
        stats["matching_exclusions"] += 1
    return stats


if __name__ == "__main__":
    print(certificate())
