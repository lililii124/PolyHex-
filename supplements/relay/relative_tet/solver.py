"""Exact relative tetrahedralization of a rational polyhedral 3-manifold.

The input is an embedded closed triangle complex, oriented out of the solid.
Vertices may be integers, Fraction values, or rational strings. The old
vertices form an unchanged prefix of the output; added vertices are interior.
No external packages, floating-point predicates, trial perturbations or
tetrahedralization proposals are used. See README.md for scope and complexity.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from heapq import heapify, heappop, heappush
from math import gcd, lcm
from operator import index

if not __debug__:
    raise RuntimeError("Run without -O; the geometric certificate uses assertions.")


def _dot(x, y):
    return x[0]*y[0] + x[1]*y[1] + x[2]*y[2]


def _eval(h, p):
    return _dot(h, p) + h[3]*p[3]


def _cross(a, b):
    return (a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2],
            a[0]*b[1] - a[1]*b[0])


def _diff(b, a):
    return tuple(b[i]*a[3] - a[i]*b[3] for i in range(3))


def _triple(a, b, c):
    return _dot(a, _cross(b, c))


def _primitive(v):
    g = gcd(*v)
    if not g:
        raise ValueError("Zero direction or zero plane")
    return tuple(a//g for a in v)


def _homogeneous(x):
    d = lcm(*(a.denominator for a in x))
    return tuple(int(d*a) for a in x) + (d,)


def _xyz(p):
    return tuple(Q(a, p[3]) for a in p[:3])


def _sum_h(points):
    return _primitive(tuple(map(sum, zip(*points))))


def _through(p, n):
    return _primitive(tuple(p[3]*x for x in n) + (-_dot(n, p),))


def _surface(a, b, c):
    return _through(a, _cross(_diff(b, a), _diff(c, a)))


def _canonical(h):
    return h if next(x for x in h if x) > 0 else tuple(-x for x in h)


def _orient(a, b, c, d):
    return _triple(_diff(b, a), _diff(c, a), _diff(d, a))


def _volume6(a, b, c, d):
    return Q(_orient(a, b, c, d), a[3]**3*b[3]*c[3]*d[3])


def _cycle(f):
    i = f.index(min(f))
    return f[i:] + f[:i]


def _edges(f):
    return zip(f, f[1:]+f[:1])


def _facets(t):
    a, b, c, d = t
    return ((b,c,d), (a,d,c), (a,b,d), (a,c,b))


def _ring(neighbors):
    """Order the degree-two graph of a cut section or a surface link."""
    if len(neighbors) < 3 or any(len(v) != 2 for v in neighbors.values()):
        raise ValueError("Expected degree two in a polygonal cycle")
    v = min(neighbors)
    out = [v, min(neighbors[v])]
    while True:
        i, j = out[-2:]
        k, = neighbors[j] - {i}
        if k == v:
            break
        out.append(k)
    if len(out) != len(neighbors):
        raise ValueError("Disconnected vertex link")
    return tuple(out)


def _triangle_planes(H, f):
    a, b, c = [H[i] for i in f]
    plane = _surface(a, b, c)
    inward = tuple(_through(p, _cross(plane, _diff(q, p)))
                   for p, q in ((a,b), (b,c), (c,a)))
    return plane, inward


def _prepare(points, triangles):
    P = [tuple(map(Q, p)) for p in points]
    F = [tuple(map(index, f)) for f in triangles]
    if len(P) < 4 or not F or any(len(p) != 3 for p in P) or len(set(P)) != len(P):
        raise ValueError("Provide distinct 3D points and a nonempty triangle shell")
    H = list(map(_homogeneous, P))
    directed = {}
    graph = defaultdict(lambda: defaultdict(set))
    facets = []
    for k, f in enumerate(F):
        if len(set(f)) != 3 or len(f) != 3 or min(f) < 0 or max(f) >= len(P):
            raise ValueError("Invalid triangle")
        facets.append(_triangle_planes(H, f))
        for z in range(3):
            i, j, v = f[z-2], f[z-1], f[z]
            if (i,j) in directed:
                raise ValueError("Nonmanifold or inconsistently oriented edge")
            directed[i,j] = k
            graph[v][i].add(j)
            graph[v][j].add(i)
    if any((j,i) not in directed for i,j in directed):
        raise ValueError("Open or inconsistently oriented surface")
    for neighbors in graph.values():
        _ring(neighbors)
    if len(graph) != len(H):
        raise ValueError("All input points must occur in the boundary triangles")
    return P, H, F, directed, facets


def _planes(H, directed, facets):
    # Distinct adjacent support planes already cut their common line.
    # Additional transverse planes are needed only for coplanar neighbors.
    support = [_canonical(f[0]) for f in facets]
    planes = dict.fromkeys(support)
    n0 = len(planes)
    for (i,j), k in sorted(directed.items()):
        if i >= j or support[k] != support[directed[j,i]]:
            continue
        a, b = H[i], H[j]
        if any(g != support[k] and not _eval(g, a) and not _eval(g, b)
               for g in planes):
            continue
        e = _diff(b, a)
        # A rational plane normal transverse to the coplanar support.
        normal = _cross(e, support[k])
        h = _canonical(_through(a, normal))
        assert h != support[k] and not _eval(h, b)
        planes[h] = None
    return list(planes), n0


class _Arrangement:
    """Face-to-face clipping of the whole box, using primitive integer lifts."""

    def __init__(self, P, H):
        self.H = H.copy()
        self.idx = {p:i for i,p in enumerate(H)}
        box = [(min(seq)-1, max(seq)+1) for seq in zip(*P)]
        v = [self.add(_homogeneous(tuple(box[k][(i>>k)&1] for k in range(3))))
             for i in range(8)]
        faces = []
        for face in [(0,1,3,2),(4,5,7,6),(0,1,5,4),(2,3,7,6),(0,2,6,4),(1,3,7,5)]:
            faces.append((None, tuple(v[i] for i in face)))
        self.box = tuple(faces)

    def add(self, p):
        v = self.idx.setdefault(p, len(self.H))
        if v == len(self.H):
            self.H.append(p)
        return v

    def cut(self, cells, h, keep_negative=False):
        side = ({i:_eval(h, self.H[i]) for _,f in cells[0] for i in f}
                if len(cells)==1 else [_eval(h, p) for p in self.H])
        out = []
        cache = {}

        def crossing(i, j):
            edge = (i,j) if i < j else (j,i)
            if edge in cache:
                return cache[edge]
            if side[i] < 0:
                i, j = j, i
            p, q = self.H[i], self.H[j]
            w = _primitive(tuple(side[i]*b-side[j]*a for a,b in zip(p,q)))
            assert w[3] > 0 and _eval(h, w) == 0
            u = self.add(w)
            if isinstance(side, dict):
                side[u] = 0
            elif u == len(side):
                side.append(0)
            cache[edge] = u
            return u

        for cell in cells:
            neg = pos = False
            for _, f in cell:
                for i in f:
                    neg |= side[i] < 0
                    pos |= side[i] > 0
                if neg and pos:
                    break
            assert neg or pos
            if not (neg and pos):
                if neg or not keep_negative:
                    out.append(cell)
                continue
            below, above = [], []
            graph = defaultdict(set)
            for g, f in cell:
                a, b, zero = [], [], []
                for i, j in _edges(f):
                    if side[i] <= 0:
                        a.append(i)
                    if side[i] >= 0:
                        b.append(i)
                    if side[i] == 0:
                        zero.append(i)
                    if side[i]*side[j] < 0:
                        v = crossing(i, j)
                        a.append(v)
                        b.append(v)
                        zero.append(v)
                if len(a) >= 3:
                    below.append((g, tuple(a)))
                if len(b) >= 3:
                    above.append((g, tuple(b)))
                if len(zero) >= 2:
                    i, j = zero
                    graph[i].add(j)
                    graph[j].add(i)
            section = (h, _ring(graph))
            below.append(section)
            above.append(section)
            out.append(tuple(below))
            if not keep_negative:
                out.append(tuple(above))
        return out


def _kernel(P, H, facets):
    """A strict kernel point if one exists, via convex half-space clipping."""
    planes = list(dict.fromkeys(data[0] for data in facets))
    q = _sum_h(H)
    if all(_eval(h,q) < 0 for h in planes):
        return q
    box = _Arrangement(P, H)
    cells = [box.box]
    for h in planes:
        cells = box.cut(cells, h, keep_negative=True)
        if not cells:
            return None
    q = _sum_h(box.H[i] for i in {j for _,f in cells[0] for j in f})
    assert all(_eval(h,q) < 0 for h in planes)
    return q


def _pull(face):
    a = _cycle(face)
    return [(a[0], a[j], a[j+1]) for j in range(1, len(a)-1)]


def _classify(H, cells, facets, local=False):
    """Union nonshell neighbors, labeling both sides of each shell facet."""
    by_plane = defaultdict(list)
    for k, (h, edges) in enumerate(facets):
        by_plane[_canonical(h)].append((k, edges))
    leader = list(range(len(cells)))
    size = [1]*len(cells)

    def find(i):
        while leader[i] != i:
            leader[i] = leader[leader[i]]
            i = leader[i]
        return i

    def merge(i, j):
        i, j = find(i), find(j)
        if i != j:
            if size[i] < size[j]:
                i, j = j, i
            leader[j] = i
            size[i] += size[j]

    assigned = []
    labels = {}
    owner = {}
    for i, cell in enumerate(cells):
        for g, f in cell:
            if g is None:
                assigned.append((i, False))
                continue
            code = tuple(sorted(f))
            if code not in owner:
                owner[code] = i
                continue
            j = owner.pop(code)
            found = None
            if g in by_plane:
                center = _sum_h(H[u] for u in f)
                for k, edges in by_plane[g]:
                    if all(_eval(h, center) >= int(not local) for h in edges):
                        if found is not None and (not local or facets[found][0] != facets[k][0]):
                            raise ValueError("Overlapping boundary triangles")
                        found = k
            if found is None:
                merge(i, j)
                continue
            h, edges = facets[found]
            if not local:
                assert all(_eval(e, H[u]) >= 0 for u in f for e in edges)
            u = next(x for _, a in cell for x in a if x not in f)
            value = _eval(h, H[u])
            assert value
            assigned.extend(((i, value < 0), (j, value > 0)))
            if local:
                labels[code] = h
            else:
                for tri in _pull(f):
                    key = tuple(sorted(tri))
                    assert key not in labels
                    labels[key] = found
    assert not owner
    state = {}
    for i, inside in assigned:
        if state.setdefault(find(i), inside) != inside:
            raise ValueError("Inconsistent orientation or self-intersecting shell")
    return [c for i,c in enumerate(cells) if state[find(i)]], labels


def _outline(T):
    """Oriented skin of an abstract tetrahedral 3-chain."""
    occ = {}
    paired = set()
    for t in T:
        for f in _facets(t):
            key = tuple(sorted(f))
            assert key not in paired
            if key in occ:
                assert _cycle(occ.pop(key)) == _cycle(f[::-1])
                paired.add(key)
            else:
                occ[key] = f
    return occ


def _initial(P, H, directed, facets, stats):
    planes, supports = _planes(H, directed, facets)
    box = _Arrangement(P, H)
    cells = [box.box]
    for h in planes:
        cells = box.cut(cells, h)
    inside, labels = _classify(box.H, cells, facets)
    assert inside and set(labels.values()) == set(range(len(facets)))
    stats.update(support_planes=supports, transverse_planes=len(planes)-supports,
                 arrangement_cells=len(cells), solid_cells=len(inside))
    T = []
    for cell in inside:
        apex = min(i for _,f in cell for i in f)
        for _, f in cell:
            if apex in f:
                continue
            for a,b,c in _pull(f):
                s = _orient(*(box.H[i] for i in (apex,a,b,c)))
                assert s
                T.append((apex,a,b,c) if s > 0 else (apex,c,b,a))
    used = sorted({i for t in T for i in t})
    assert used[:len(H)] == list(range(len(H)))
    mapping = {v:i for i,v in enumerate(used)}
    H = [box.H[i] for i in used]
    T = [tuple(mapping[v] for v in t) for t in T]
    labels = {tuple(mapping[v] for v in f):k for f,k in labels.items()}
    skin = _outline(T)
    assert skin.keys() == labels.keys()
    return H, T, [(f, labels[key]) for key,f in skin.items()]


def _fan(wedges):
    """Boundary of one planar patch, closing its path across the old seam."""
    nxt = dict(wedges)
    assert len(nxt) == len(wedges) == len(set(nxt.values()))
    starts = nxt.keys() - set(nxt.values())
    if starts:
        v, = starts
    else:
        v = min(nxt)
    loop = [v]
    while v in nxt:
        v = nxt.pop(v)
        if v == loop[0]:
            break
        loop.append(v)
    assert not nxt and len(loop) >= 3
    return loop


def _ears(H, polygon, n):
    """Exact ear clipping retaining collinear boundary vertices."""
    def turn(i, j, k):
        return _triple(n, _diff(H[j], H[i]), _diff(H[k], H[i]))

    p = polygon.copy()
    while len(p) > 3:
        for i in range(len(p)):
            a, b, c = p[i-2], p[i-1], p[i]
            if turn(a,b,c) <= 0:
                continue
            if any(turn(a,b,v) >= 0 and turn(b,c,v) >= 0 and turn(c,a,v) >= 0
                   for v in p if v not in (a,b,c)):
                continue
            yield (a,b,c)
            del p[i-1]
            break
        else:
            raise ValueError("No admissible ear in a boundary patch")
    assert turn(*p) > 0
    yield tuple(p)


def _inward(normals):
    a = normals[0]
    if len(normals) == 1 or not any(_cross(a, normals[1])):
        d = tuple(-x for x in a)
    else:
        b = normals[1]
        aa, ab, bb = _dot(a,a), _dot(a,b), _dot(b,b)
        d = tuple((ab-bb)*x + (ab-aa)*y for x,y in zip(a,b))
    d = _primitive(d)
    assert all(_dot(d, n) < 0 for n in normals)
    return d


def _move(H, v, star, normals):
    """Stay strictly behind every opposite face, with a dyadic step."""
    p = H[v]
    d = _inward(normals)
    num = den = None
    for t in star:
        face = _facets(t)[t.index(v)]
        h = _surface(*(H[i] for i in face))
        value, slope = -_eval(h, p), _dot(h, d)
        assert value > 0
        if slope > 0:
            q = p[3]*slope
            if num is None or value*den < num*q:
                num, den = value, q
    # The star is bounded, so an inward ray must exit its opposite link.
    assert num is not None
    k = num.bit_length()-den.bit_length()-2
    u, w = 1 << max(k,0), 1 << max(-k,0)
    assert 0 < u*den < w*num
    H[v] = _primitive(tuple(w*p[j]+p[3]*u*d[j] for j in range(3)) + (p[3]*w,))
    assert all(_orient(*(H[i] for i in t)) > 0 for t in star)


def _restore(H, T, patches, facets, original_count, stats):
    """Delete each added surface vertex by re-coning its closed star in place."""
    around = defaultdict(set)
    incident = defaultdict(list)
    for f,k in patches:
        for v in f:
            around[v].add((f,k))
    for t in T:
        for v in t:
            incident[v].append(t)
    queue = [(len(fs),v) for v,fs in around.items() if v >= original_count]
    heapify(queue)
    extra = len(queue)
    assert len(patches) == len(facets)+2*extra
    stats.update(initial_tetrahedra=len(T), initial_boundary=len(patches),
                 extra_boundary_points=extra)
    n0 = len(T)
    histogram = Counter()
    seam_count = 0
    while queue:
        degree, v = heappop(queue)
        if degree != len(around[v]):
            continue
        assert 3 <= degree <= 6
        histogram[degree] += 1
        wedges = defaultdict(list)
        for f,k in sorted(around[v]):
            j = f.index(v)
            wedges[k].append((f[j-2],f[j-1]))
        assert 1 <= len(wedges) <= 2
        seam_count += len(wedges) == 2
        replacement = []
        normals = []
        for k in sorted(wedges):
            plane = facets[k][0]
            assert _eval(plane, H[v]) == 0
            poly = _fan(wedges[k])
            normals.append(plane[:3])
            replacement.extend((f,k) for f in _ears(H, poly, plane[:3]))
        assert len(replacement) == degree-2
        _move(H, v, incident[v], normals)
        touched = set()
        for f,k in list(around[v]):
            for i in f:
                around[i].remove((f,k))
                touched.add(i)
        for f,k in replacement:
            t = (v,) + f
            assert _orient(*(H[i] for i in t)) > 0
            T.append(t)
            for i in t:
                incident[i].append(t)
            for i in f:
                around[i].add((f,k))
        for i in touched:
            if i >= original_count and around[i]:
                heappush(queue, (len(around[i]),i))
    assert sum(histogram.values()) == extra and len(T) <= n0+4*extra
    assert all(not faces or i < original_count for i,faces in around.items())
    stats.update(removed_on_original_edges=seam_count, removed_inside_faces=extra-seam_count,
                 degrees=dict(sorted(histogram.items())))


def _verify(H, T, F):
    """Signed determinants, opposite internal faces, exact boundary and volume."""
    assert len(set(H)) == len(H)
    assert {v for t in T for v in t} == set(range(len(H)))
    assert len({tuple(sorted(t)) for t in T}) == len(T)
    skin = _outline(T)
    assert {key:_cycle(f) for key,f in skin.items()} == {
        tuple(sorted(f)):_cycle(f) for f in F}
    total = Q(0)
    minimum = None
    for t in T:
        x = _volume6(*(H[i] for i in t))
        assert x > 0
        total += x
        minimum = x if minimum is None else min(minimum,x)
    vol = sum(Q(_triple(H[i],H[j],H[k]), H[i][3]*H[j][3]*H[k][3]) for i,j,k in F)
    assert total == vol
    return total/6, minimum/6


def verify(points, tetrahedra, triangles):
    """Return (volume, smallest_tetrahedron_volume), using exact arithmetic."""
    H = [_homogeneous(tuple(map(Q,p))) for p in points]
    return _verify(H, list(map(tuple,tetrahedra)), list(map(tuple,triangles)))


def tetrahedralize(points, triangles, *, star=True, adaptive=True, local=True, stats=None):
    """Return (P,T) preserving the exact oriented input triangles.

    The input must be a valid embedded closed triangle 2-manifold enclosing
    the region, with outward orientation, including around cavities. Every
    point must occur in the shell. Tetrahedra have positive det(b-a,c-a,d-a).
    Set star=False to force plane subdivision and closed-star restoration.
    Set adaptive=False to cut all cells by all face supports.
    Set local=False to also extend coplanar edge cuts to global planes.
    Pass a dictionary as stats to record the intermediate sizes.
    """
    if stats is None:
        stats = {}
    P, H, F, directed, facets = _prepare(points, triangles)
    stats.update(input_vertices=len(P), input_triangles=len(F))
    if star and len(P) == 4 and len(F) == 4:
        T = [(next(i for i in range(4) if i not in F[0]),)+F[0]]
        stats["method"] = "single tetrahedron"
    else:
        kernel = _kernel(P,H,facets) if star else None
        if kernel is not None:
            T = [(len(H),)+f for f in F]
            H.append(kernel)
            stats["method"] = "strict kernel"
        else:
            if adaptive and local:
                from .adaptive import initial
                stats["method"] = "adaptive BSP"
                H,T,patches = initial(P,H,F,facets,stats)
            else:
                stats["method"] = "local overlay" if local else "arrangement"
                H,T,patches = (_local if local else _initial)(P,H,directed,facets,stats)
            _restore(H,T,patches,facets,len(P),stats)
    total, minimum = _verify(H,T,F)
    out = list(map(_xyz,H))
    assert out[:len(P)] == P
    stats.update(vertices=len(H), tetrahedra=len(T), volume=str(total),
                 smallest_tet_volume=str(minimum),
                 max_lift_bits=max(abs(x).bit_length() for p in H for x in p))
    return out,T


def _clip_polygon(polygon, edges):
    """Intersect a convex face with the three closed half-planes of a triangle."""
    for h in edges:
        side = [_eval(h, p) for p in polygon]
        if max(side) <= 0:
            return []
        if min(side) >= 0:
            continue
        clipped = []
        for i, p in enumerate(polygon):
            j = (i+1) % len(polygon)
            a, b = side[i], side[j]
            if a >= 0:
                clipped.append(p)
            if a*b < 0:
                clipped.append(_primitive(tuple(abs(b)*x+abs(a)*y
                                                  for x,y in zip(p, polygon[j]))))
        if len(clipped) < 3:
            return []
        polygon = clipped
    return polygon


def _insert_collinear(H, face, cuts):
    ordered = []
    for a,b in _edges(face):
        ordered.append(a)
        middle = cuts.get((min(a,b), max(a,b)))
        if middle:
            e = _diff(H[b], H[a])
            k = next(j for j in range(3) if e[j])
            ordered.extend(sorted(middle, key=lambda i:Q(H[i][k], H[i][3]), reverse=e[k]<0))
    return ordered


def _local(P, H, directed, facets, stats):
    """Cut by support planes only. Impose coplanar seams on each surface facet."""
    by_plane = defaultdict(list)
    for k, (h, edges) in enumerate(facets):
        by_plane[h].append((k, edges))
    planes = list(dict.fromkeys(_canonical(h) for h in by_plane))
    box = _Arrangement(P, H)
    cells = [box.box]
    for h in planes:
        cells = box.cut(cells, h)
    inside, surface = _classify(box.H, cells, facets, local=True)
    assert inside and surface
    stats.update(support_planes=len(planes), transverse_planes=0,
                 arrangement_cells=len(cells), solid_cells=len(inside))
    labels = {}
    faces = {}
    cuts = defaultdict(set)
    for cell in inside:
        for _, f in cell:
            code = tuple(sorted(f))
            if code not in surface:
                continue
            assert code not in faces
            poly = [box.H[i] for i in f]
            triangles = []
            for k, edges in by_plane[surface[code]]:
                patch = _clip_polygon(poly, edges)
                if not patch:
                    continue
                g = tuple(box.add(w) for w in patch)
                assert len(set(g)) == len(g)
                assert all(_eval(e, p) >= 0 for p in patch for e in edges)
                for i in set(g)-set(f):
                    for a, b in _edges(f):
                        if not any(_cross(_diff(box.H[i],box.H[a]), _diff(box.H[b],box.H[a]))):
                            cuts[min(a,b),max(a,b)].add(i)
                for tri in _pull(g):
                    key = tuple(sorted(tri))
                    assert key not in labels
                    labels[key] = k
                    triangles.append(tri)
            assert triangles
            faces[code] = triangles
    assert set(labels.values()) == set(range(len(facets)))
    T = []
    centers = 0
    for cell in inside:
        vertices = {i for _,f in cell for i in f}
        candidates = vertices.copy()
        groups = []
        for _, f in cell:
            code = tuple(sorted(f))
            if code not in faces:
                polygon = _insert_collinear(box.H, f, cuts)
                if len(polygon) == len(f):
                    faces[code] = _pull(f)
                else:
                    h = _surface(*(box.H[i] for i in f[:3]))
                    faces[code] = list(_ears(box.H, polygon, h[:3]))
            tris = faces[code]
            # Pulling from an original extreme vertex is legal exactly when
            # every facet incident to it already has the compatible fan.
            common = set(tris[0]).intersection(*tris[1:])
            candidates.difference_update(set(f)-common)
            groups.append((f,tris))
        if candidates:
            apex = min(candidates)
        else:
            centers += 1
            apex = box.add(_sum_h(box.H[i] for i in vertices))
        for f, tris in groups:
            if apex in f:
                continue
            for a,b,c in tris:
                s = _orient(*(box.H[i] for i in (apex,a,b,c)))
                assert s
                T.append((apex,a,b,c) if s > 0 else (apex,c,b,a))
    stats.update(interior_cone_centers=centers,
                 inserted_cell_edge_points=sum(map(len,cuts.values())))
    used = sorted({i for t in T for i in t})
    assert used[:len(H)] == list(range(len(H)))
    mapping = {v:i for i,v in enumerate(used)}
    H = [box.H[i] for i in used]
    T = [tuple(mapping[v] for v in t) for t in T]
    labels = {tuple(mapping[v] for v in f):k for f,k in labels.items()}
    skin = _outline(T)
    assert skin.keys() == labels.keys()
    return H, T, [(f, labels[key]) for key,f in skin.items()]
