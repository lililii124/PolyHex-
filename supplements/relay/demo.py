"""Reconstruct and audit every complete volume mesh in the inset viewer."""
import json
import front, rings, contact
from verify_hex import _SIDES, verify
from prism import need, ROOT

CASES = [
    ("annulus", "三角通孔"),
    ("odd", "内外双壳"),
    ("cavity", "立方空腔"),
    ("tilted", "斜面长方体"),
    ("single", "单面加密"),
    ("offset", "非等比内缩"),
    ("skew", "斜向内缩"),
]


def frames(name, title, exact):
    data = json.loads((ROOT / f"ring-{name}.json").read_bytes())
    shell, volume = front.read_boundary(data)
    reduced, history = rings.reduce(shell)
    cells, _ = front.find_mesh(reduced)
    need(cells and len(cells) + 5 * len(history) <= 50, "small meshes required")
    expected, _ = front.read_boundary(reduced)
    frames = []

    def save(replaced):
        result = verify(cells, expected, volume)
        contact.audit(cells)
        pts = {}
        ids = [[pts.setdefault(p, len(pts)) for p in h] for h in cells]
        labels = [0] * len(cells)
        if replaced is not None:
            labels[replaced] = 3
            labels[-5:] = [1] * 5
        frames.append(
            dict(
                pts=[[float(x) for x in p] for p in pts],
                cells=ids,
                labels=labels,
                changed=replaced,
                pairs=result["interior_faces"],
                boundary=len(expected),
            )
        )

    save(None)
    for outer, inner in history:
        (i,) = [j for j, h in enumerate(cells) if any(set(q) == set(outer) for q in rings.faces(h))]
        core, *walls = rings.lift(cells[i], outer, inner)
        cells[i] = core
        cells.extend(walls)
        expected = [q for q in expected if set(q) != set(outer)]
        expected.append(inner)
        expected.extend((outer[j - 1], outer[j], inner[j], inner[j - 1]) for j in range(4))
        save(i)
    verify(cells, shell, volume)
    pts = {}
    ids = [[pts.setdefault(p, len(pts)) for p in h] for h in cells]
    exact[name] = dict(
        points=list(pts),
        hex8=ids,
        boundary=[[pts[p] for p in q] for q in shell],
        volume=str(volume),
    )
    print(name, [len(f["cells"]) for f in frames])
    return dict(name=f"ring-{name}", title=title, frames=frames, volume=str(volume))


if __name__ == "__main__":
    exact = {}
    data = dict(faces=_SIDES, models=[frames(n, t, exact) for n, t in CASES])
    (ROOT / "ring-meshes.json").write_bytes(
        (json.dumps(exact, default=str, separators=(",", ":")) + "\n").encode()
    )
    page = (ROOT / "demo.template").read_text(encoding="utf8")
    (ROOT / "Demo.html").write_bytes(
        page.replace("__DATA__", json.dumps(data, separators=(",", ":"))).encode()
    )
