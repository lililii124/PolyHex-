"""Build an offline slice by visiting one rational block at a time."""
import json
from collections import Counter, defaultdict
from fractions import Fraction as Q
from prism import ROOT, build, coordinates, need
from verify_hex import _SIDES

GROUPS = dict(
    prism="端部",
    top="端部",
    left="侧部",
    right="侧部",
    turn="转向",
    transfer="转向",
    fold="折叠",
    residual="折叠",
    direct="补全",
    pass_="转向",
    straight="转向",
    gate0="折叠",
    gate1="折叠",
    saddle0="补全",
    saddle1="补全",
    adjust0="侧部",
    adjust1="侧部",
)
GROUPS["pass"] = GROUPS.pop("pass_")


def sliced(source, z=Q(37, 101)):
    xyz, shell, *_ = coordinates(source)
    ids = {}
    edges = Counter()
    polygons = []
    spans = []
    count = 0

    def intersect(a, b):
        d, e = a[2] - z, b[2] - z
        xy = tuple((d * b[j] - e * a[j]) / (d - e) for j in range(2))
        return ids.setdefault(xy, len(ids))

    def polygon(cell):
        levels = [p[2] - z for p in cell]
        need(all(levels), "plane touches a vertex")
        if not min(levels) < 0 < max(levels):
            return None
        neighbors = defaultdict(list)
        for f in _SIDES:
            cut = [
                intersect(cell[i], cell[j])
                for i, j in zip(f, f[1:] + f[:1])
                if levels[i] * levels[j] < 0
            ]
            if cut:
                u, v = cut
                neighbors[u].append(v)
                neighbors[v].append(u)
                edges[min(u, v), max(u, v)] += 1
        path = [next(iter(neighbors))]
        while True:
            a, b = neighbors[path[-1]]
            nxt = b if len(path) > 1 and path[-2] == a else a
            if nxt == path[0]:
                break
            need(nxt not in path, "self-returning section")
            path.append(nxt)
        need(3 <= len(path) == len(neighbors) <= 6, "incorrect section")
        return path

    for block in build(source):
        spans.append([count, GROUPS[block.kind]])
        for cell in block.materialize():
            cut = polygon(cell)
            if cut:
                polygons.append([count, *cut])
            count += 1
        del cell
    rim = {
        tuple(
            sorted(
                (
                    intersect(xyz[i], xyz[j])
                    for i, j in zip(f, f[1:] + f[:1])
                    if (xyz[i][2] - z) * (xyz[j][2] - z) < 0
                )
            )
        )
        for f in shell
    } - {()}
    need(all(n in (1, 2) for n in edges.values()), "bad section incidence")
    need(rim == {e for e, v in edges.items() if v == 1}, "wrong section boundary")
    need(len(ids) - len(edges) + len(polygons) == 1, "non-disk Euler count")
    stats = dict(
        volume_cells=count,
        section_cells=len(polygons),
        section_vertices=len(ids),
        section_edges=len(edges),
        outer_edges=len(rim),
        z=str(z),
    )
    return dict(
        points=[[float(t) for t in p] for p in ids],
        cells=polygons,
        outer=sorted(rim),
        parents=spans,
        report=stats,
        shell=[[[float(x) for x in xyz[v]] for v in q] for q in shell],
    )


if __name__ == "__main__":
    data = sliced(json.loads((ROOT / "best.json").read_bytes()))
    page = (ROOT / "section.template").read_text(encoding="utf8")
    (ROOT / "Section.html").write_bytes(
        page.replace("/*DATA*/", json.dumps(data, separators=(",", ":"))).encode()
    )
    print(json.dumps(data["report"]))
