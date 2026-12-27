"""Adaptive support-plane subdivision and a conforming polygon overlay.

Only split a convex leaf along a plane containing a shell fragment through
the open interior of that leaf. Opposite subdivisions need not match until
the final two-dimensional overlay. Integer homogeneous arithmetic throughout.
"""
from collections import defaultdict
from itertools import combinations
from .solver import (_Arrangement, _canonical, _clip_polygon, _cross, _diff,
                     _ears, _edges, _eval, _insert_collinear, _orient, _outline,
                     _primitive, _pull, _sum_h, _surface, _through)


def _choose(active):
    """Prefer fewer new polygon fragments, then a balanced split."""
    candidates = dict.fromkeys(h for h,_ in active)
    best = None
    pick = None
    for h in candidates:
        neg = pos = cuts = 0
        for g, poly in active:
            if h == g:
                continue
            sides = [_eval(h,p) for p in poly]
            a, b = min(sides) < 0, max(sides) > 0
            neg += a
            pos += b
            cuts += a and b
            if best and cuts > best[0]:
                break
        else:
            cost = (cuts, max(neg,pos))
            if best is None or cost < best:
                pick, best = h, cost
    assert pick is not None
    return pick


def _subdivide(box, active):
    solid = []
    planes = []
    stack = [(box.box, active)]
    while stack:
        cell, fragments = stack.pop()
        h = _choose(fragments)
        tag = len(planes)
        planes.append(h)
        children = box.cut([cell], h)
        assert len(children) == 2
        parts = ([], [])
        for g, poly in fragments:
            if _canonical(g) == _canonical(h):
                continue
            signs = [_eval(h, p) for p in poly]
            if min(signs) < 0 < max(signs):
                for i, normal in enumerate((tuple(-x for x in h),h)):
                    cut = _clip_polygon(poly, [normal])
                    assert len(cut) >= 3
                    parts[i].append((g, cut))
            else:
                assert min(signs) < 0 or max(signs) > 0
                parts[int(max(signs) > 0)].append((g, poly))
        for side, child in enumerate(children):
            assert child[-1][0] == h
            child = child[:-1] + (((tag,side), child[-1][1]),)
            if parts[side]:
                stack.append((child, parts[side]))
            elif side == 0:
                # At a relative interior point of the splitter fragment
                # the negative child is locally solid. With no remaining
                # fragment, its entire connected open interior is solid.
                solid.append(child)
    return planes, solid


def _halfplanes(polygon):
    n = _surface(*polygon[:3])
    return [_through(a, _cross(n, _diff(b,a))) for a,b in _edges(polygon)]


def _line(a, b):
    return _canonical(_primitive(tuple(a[i]*b[j]-a[j]*b[i] for i,j in combinations(range(4),2))))


def _cuts(H, patches):
    """Insert every overlay-edge endpoint into all collinear containing edges."""
    lines = defaultdict(set)
    edges = {}
    for f,_ in patches:
        for a,b in _edges(f):
            pair = (a,b) if a < b else (b,a)
            line = _line(H[a],H[b])
            lines[line].update(pair)
            edges[pair] = line
    result = {}
    for pair, line in edges.items():
        if len(lines[line]) < 3:
            continue
        a, b = [H[i] for i in pair]
        direction = _diff(b,a)
        k = next(i for i,x in enumerate(direction) if x)
        if direction[k] < 0:
            a,b = b,a
        middle = [i for i in lines[line]
                  if H[i][k]*a[3] > a[k]*H[i][3] and H[i][k]*b[3] < b[k]*H[i][3]]
        if middle:
            result[pair] = middle
    return result


def _overlay(box, cells, planes, facets):
    by_plane = defaultdict(list)
    for k,(out,edges) in enumerate(facets):
        by_plane[out].append((k,edges))
    walls = defaultdict(list)
    patches = []
    incident = defaultdict(list)

    def patch(poly, k, *owners):
        if poly:
            for owner in owners:
                incident[owner].append(len(patches))
            patches.append((tuple(box.add(p) for p in poly), k))

    # Overlay each side of a splitter separately with the prescribed shell.
    for i,cell in enumerate(cells):
        for key, f in cell:
            assert key is not None
            j, side = key
            normal = planes[j] if side == 0 else tuple(-x for x in planes[j])
            polygon = [box.H[v] for v in f]
            walls[key].append((i,polygon))
            for k,edges in by_plane[normal]:
                patch(_clip_polygon(polygon,edges), k, (i,j))
    # Two solid leaves sharing positive area meet across their unique
    # common ancestral splitter. Overlay their two convex facet polygons.
    for j in range(len(planes)):
        for i,p in walls[j,0]:
            constraints = _halfplanes(p)
            for k,q in walls[j,1]:
                patch(_clip_polygon(q,constraints), None, (i,j),(k,j))
    cuts = _cuts(box.H, patches)
    triangles = []
    labels = {}
    for f, k in patches:
        g = _insert_collinear(box.H, f, cuts)
        if len(g) == len(f):
            tris = _pull(f)
        else:
            h = _surface(*(box.H[i] for i in f[:3]))
            tris = list(_ears(box.H, g, h[:3]))
        triangles.append(tris)
        if k is not None:
            for tri in tris:
                key = tuple(sorted(tri))
                assert key not in labels
                labels[key] = k
    assert set(labels.values()) == set(range(len(facets)))
    return incident, triangles, labels, len(cuts)


def initial(P, H, F, facets, stats):
    box = _Arrangement(P,H)
    active = [(data[0], [H[i] for i in f]) for data,f in zip(facets,F)]
    planes, cells = _subdivide(box,active)
    inc, triangles, labels, nsplit = _overlay(box,cells,planes,facets)
    T = []
    centers = 0
    for j,cell in enumerate(cells):
        vertices = {v for _,f in cell for v in f}
        candidates = vertices.copy()
        groups = []
        for (tag,side),f in cell:
            fs = [t for patch in inc[j,tag] for t in triangles[patch]]
            assert fs
            common = set(fs[0]).intersection(*fs[1:])
            candidates.difference_update(set(f)-common)
            groups.append((f,fs))
        if candidates:
            apex = min(candidates)
        else:
            apex = box.add(_sum_h(box.H[i] for i in vertices))
            centers += 1
        for f,fs in groups:
            if apex in f:
                continue
            for a,b,c in fs:
                value = _orient(*(box.H[v] for v in (apex,a,b,c)))
                assert value
                T.append((apex,a,b,c) if value > 0 else (apex,c,b,a))
    stats.update(support_planes=len(set(map(_canonical,planes))), splitting_steps=len(planes),
                 leaves=len(planes)+1, solid_cells=len(cells), overlay_patches=len(triangles),
                 split_overlay_edges=nsplit, interior_cone_centers=centers)
    used = sorted({i for t in T for i in t})
    assert used[:len(H)] == list(range(len(H)))
    mapping = {v:i for i,v in enumerate(used)}
    H = [box.H[i] for i in used]
    T = [tuple(mapping[v] for v in t) for t in T]
    labels = {tuple(mapping[v] for v in f):k for f,k in labels.items()}
    skin = _outline(T)
    assert skin.keys() == labels.keys()
    return H, T, [(f, labels[key]) for key,f in skin.items()]
