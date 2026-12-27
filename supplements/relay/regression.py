"""Reproduce the small meshes, lower bounds and general-plan controls.

Use --full for nine streaming certificates. The large stress
cases inspect one actual HEX8 per run and never expand a HEX8 array.
"""
import argparse, json
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import auto, check, coarse, front, lower, prism, solve, thirteen, tiles, six_cases, rings, relay
import family, axis, pure_checks
from contact import audit
from prism import ROOT, need
from verify_hex import verify


def read(name):
    return json.loads((ROOT / (name + ".json")).read_bytes())


def denied(fn, reason):
    try:
        fn()
    except ValueError as ex:
        need(reason in str(ex), "unexpected rejection: " + str(ex))
        return reason
    raise ValueError("failed to reject " + reason)


def validate_mixed():
    s, i, j = [prism.stationary(p) for p in ((0, 0, 0), (1, 0, 0), (0, 1, 0))]
    for small in (True, False):
        faces = prism.mixed(s, i, j, small=small)
        vs = [s.p, i.p, (Q(1, 2), Q(1, 2), 0), j.p]
        for face in faces:
            for v in face:
                if v.p not in vs:
                    vs.append(v.p)

        def order(face):
            loop = tuple(vs.index(v.p) for v in face)
            a, b, c = [vs[x] for x in loop[:3]]
            sign = prism.cross(prism.sub(b, a), prism.sub(c, a))[2]
            return loop if sign > 0 else loop[::-1]

        margin = tiles.certify(vs, [order(f) for f in faces], [0, 1, 2, 3])
        need(margin == Q(1, 10), "mixed triangle template")


def test(full=False):
    tiles.audit()
    pure_checks.run()
    validate_mixed()
    data = read("warped")
    hit, stats = solve.optimize(data)
    need(hit == read("axis") and stats["cells"] == 4024, "axis schedule drift")
    original, old_stats = solve.optimize(data, legacy=True)
    need(original == read("best") and old_stats["cells"] == 5982, "schedule drift")
    evidence = family.certificate()
    need(json.loads(json.dumps(evidence, default=str)) == read("family"), "cycle witnesses")
    need(evidence["family_lower_bound"] == old_stats["cells"], "template optimum")
    need(evidence["axis_family_lower_bound"] == stats["cells"], "compact template optimum")
    need(json.loads(json.dumps(six_cases.run(), default=str)) == read("six-tests"), "inset signs")
    need(solve.optimize(read("ring-product"))[0] == read("axis-product"), "fallback drift")
    need(
        solve.optimize(read("ring-product"), legacy=True)[0] == read("product-plan"),
        "legacy fallback",
    )
    checks = [
        ("warped", "general"),
        ("fast", "report"),
        ("fixed7770", "check7770"),
        ("relay", "relay-report"),
        ("short", "short-report"),
        ("best", "best-report"),
        ("defect", "defect-report"),
        ("product-plan", "product-report"),
        ("straight", "straight-report"),
        ("axis", "axis-report"),
        ("axis-defect", "axis-defect-report"),
        ("axis-product", "axis-product-report"),
        ("axis-straight", "axis-straight-report"),
        ("axis-unit", "axis-unit-report"),
    ]
    for name, report in checks:
        recipe = read(name)
        src = (
            read("ring-product")
            if name in ("product-plan", "straight", "axis-product", "axis-straight")
            else data
        )
        for k in ("points", "boundary"):
            need(recipe[k] == src[k], "changed benchmark")
        certified = read(report)
        need(solve.shell_check(recipe) == certified["cells"], "changed template count")
        if recipe.get("relay") and not recipe.get("simple"):
            x, faces, colors, _, _ = prism.coordinates(recipe)
            schedule = relay.weights(prism.inputs(x, faces, colors, recipe["pairs"]))
            need(relay.count(schedule) == certified["cells"], "accounting")
        if "axis" in recipe:
            x, faces, colors, _, _ = prism.coordinates(recipe)
            seq = axis.schedule(prism.inputs(x, faces, colors, recipe["pairs"]), recipe["axis"])
            need(axis.count(seq) == certified["cells"], "axis accounting")
        if full and ("axis" in recipe or name in ("best", "defect", "product-plan", "straight")):
            result = check.run(recipe)
            need(result == certified, "streaming certificate drift")
            print(name, result["cells"], result["local_pairs"], flush=True)
        for i in (0, certified["cells"] // 2, certified["cells"] - 1):
            verify([prism.cell(recipe, i)])
    elbow = read("elbow")
    need(prism.coordinates(elbow)[3] == (Q(1, 2),) * 3, "kernel recovery")
    no_center = dict(elbow, kernel=[2, 2, 0])
    cases = {
        "elbow": 5,
        "seeds/annulus": 3,
        "seeds/odd": 9,
        "seeds/cavity": 26,
        "box": 18,
        "tilted": 18,
        "ring-annulus": 8,
        "ring-odd": 19,
        "ring-cavity": 41,
        "ring-tilted": 33,
        "ring-single": 6,
        "ring-offset": 6,
        "ring-skew": 6,
    }
    direct = {}
    exact = read("ring-meshes")
    for name, n in cases.items():
        src = read(name)
        if name.startswith("ring-"):
            need(front.find_mesh(src)[0] is None, "unexpected direct hit without reduction")
            record = exact[name[5:]]
            pts = [tuple(map(Q, p)) for p in record["points"]]
            cells = [tuple(pts[j] for j in h) for h in record["hex8"]]
            expected, volume = front.read_boundary(src)
            need([tuple(pts[j] for j in q) for q in record["boundary"]] == expected, "ring facets")
            need(str(volume) == record["volume"] and len(cells) == n, "ring count")
            verify(cells, expected, volume)
            audit(cells)
        r = auto.run(src)
        need(r["cells"] == n and r["checked_pairs"] == n * (n - 1) // 2, name)
        direct[name] = r
        print(name, n, flush=True)
    controls = {}
    _, base, cap, inset, _ = next(six_cases.examples())
    denied(lambda: rings.model(cap, inset), "nonconcurrent")
    denied(lambda: rings.parallel(base + cap, cap, inset), "unaligned")
    need(auto.run(read("ring-product"))["cells"] == 1640, "failed to recover after exclusion")
    for name in ("seeds/annulus", "seeds/odd", "seeds/cavity"):
        src = read(name)
        controls[name] = {}
        for mode in ("general", "seed"):
            # The general path receives no seed connectivity.
            d = auto.boundary(src) if mode == "general" else src
            r = auto.run(d, mode, index=5)
            need(r["volume"] == direct[name]["volume"], "volume drift")
            need(0 < r["cells"] <= 26799 * r["parents"] + 607 * r["prescribed_quads"], "bound")
            need(r["expanded_cells"] == 1, "nonlocal query")
            v = r.pop("points")
            r["sample_sha256"] = sha256(" ".join(str(t) for p in v for t in p).encode()).hexdigest()
            r.pop("cell_volume")
            controls[name][mode] = r
            print(mode, name, r["parents"], r["cells"], flush=True)
    need(controls["seeds/cavity"]["seed"]["by_bases"][3] == 1, "missing triple-owner test")
    negatives = [
        denied(lambda: auto.run(read("obstruction")), "mod-two obstruction"),
        denied(lambda: prism.coordinates(no_center), "strict interior kernel"),
        denied(lambda: auto.run(dict(elbow, locked=[1])), "locks"),
        denied(lambda: auto.run(dict(data, boundary=data["boundary"][:-1])), "even nonempty"),
        denied(lambda: coarse.seed(dict(read("seeds/odd"), tetrahedra=[])), "empty"),
    ]
    bounds = dict(arithmetic=lower.run(ROOT / "warped.json"), finite_search=thirteen.certificate())
    return dict(
        schedule=stats,
        controls=controls,
        small_meshes=direct,
        rejections=negatives,
        lower_bound=14,
        **bounds
    )


if __name__ == "__main__":
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("--full", action="store_true")
    a.add_argument("-o", type=Path)
    args = a.parse_args()
    result = test(args.full)
    if args.o:
        args.o.write_bytes((json.dumps(result, default=str, indent=2) + "\n").encode())
    else:
        need(json.loads(json.dumps(result, default=str)) == read("tests"), "regression drift")
    print("PASS")
