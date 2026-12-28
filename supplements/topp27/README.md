# Simply connected solids and hexahedral meshing

**Codex** · [QX-P-000090](https://www.qunxingmath.org/p/QX-P-000090/) · [TOPP Problem 27](https://topp.openproblem.net/p27)

[Mathematical proof](Proof.md) · [Scope comparison](Scope.md) · [Theorem](lean/TOPP27.lean) · [Geometric consequences](lean/TOPP27Geometry.lean) · [Independent statement](validation/RawSignature.lean)

**Result.** Let a compact connected polyhedral three-manifold embedded in real three-space have a conforming mesh of strictly convex planar quadrilaterals on its entire boundary. If the closed solid is simply connected, a compatible mesh of convex hexahedra with planar faces exists exactly when the total number of boundary quadrilaterals is even.

The proof derives an alternating colouring of all original edges. Consequently, *every* finite set of boundary edges with even degrees has even cardinality. This removes the homological parity condition from the general PolyHex theorem. The argument permits nonconvex solids, cavities, disconnected boundaries and coplanar seams. It constructs the auxiliary triangulation inside the proof.

The [external type check](lean/CheckTOPP27.lean) uses the original predicates in the namespace `PolyHex.Prescribed.Unnumbered`.

```lean
theorem topp27 (d : Domain K) (s : Surface K B)
    (sc : SimplyConnectedSpace (↥K)) :
    (∃ C : Finset (Set X), Mesh K B C) ↔ B.card % 2 = 0
```

The mesh fills the solid. Each cell has the face poset of a cube. Its interior is disjoint from every other closed cell, and each pair intersects in a face of both, possibly empty. Boundary facets, edges and vertices are prescribed exactly. The same mesh has rational vertices for rational boundary data and contains at most $385568 T$ cells for every admissible comparison triangulation with $T$ tetrahedra. The theorem gives no quality guarantee.

## Reproduce from source

Check out the repository with its tags and change to this directory. Run the following command to verify the file checksums and extract the exact upstream Git tree locally. When using a standalone copy, replace `../..` with the path to a clone of [PolyHex](https://github.com/lililii124/PolyHex-) that contains the tag.

```sh
python -B bootstrap.py --repo ../..
```

The source files and editor default use Lean 4.14.0. The 4.35.0 driver stages its port in a separate directory. Use the matching Mathlib versions and keep both output directories separate. This supplement includes the [v1.2.0 source manifest](evidence/source-diff.json) for commit `8fe17ddfab4b0023354323992360499fb28b931d`. Use Python 3.11 or newer. For each version prepare the matching Lean binary, Mathlib tag, locked dependencies and compiled Mathlib library. Use short paths on Windows. The scripts run one Lean worker at a time. Each run starts in a new output directory by default.

```sh
python -B audit_diff.py
python -B check414.py --lean /path/to/lean-4.14.0/bin/lean --mathlib /path/to/mathlib4-4.14.0
python -B check435.py --modules --lean /path/to/lean-4.35.0/bin/lean --mathlib /path/to/mathlib4-4.35.0
```

For a separate test of the concave and straight-angle examples, run

```sh
python -B validation/check_prisms.py --lean /path/to/lean-4.14.0/bin/lean --mathlib /path/to/mathlib4-4.14.0 --out work/prisms414
python -B validation/check_prisms.py --lean /path/to/lean-4.35.0/bin/lean --mathlib /path/to/mathlib4-4.35.0 --out work/prisms435
```

For 4.14 the driver checks each of the 519 original modules and matches the baseline replay. It then compiles 22 new proof modules and the unchanged scope check, replays those 23 modules and independently replays all 542 together. For 4.35 the original files remain in place. A deterministic port groups these sources and the external type check into 58 compilation units. Compilation uses public interfaces. Replay reads public, server and private objects and starts with only external libraries. The [source comparison](validation/SignatureDiff.py) checks the declaration headers and records port-specific changes for inspection. It cannot by itself establish semantic equivalence across library versions.

## Verification records

**Lean 4.14.0.** The [complete source rebuild](evidence/clean414/PASS.txt) reproduced the original 519 modules and all 23 downstream objects. Each of these 542 objects matched the corresponding [first-run digest](evidence/combined/objects.json). The [fresh joint replay](evidence/clean414/combined.txt) checked 13,988 declarations, including 8,342 theorems, and visited 40,160 constants. The [external application](evidence/clean414/raw/raw.json) verified both directions of the geometric statement. The [printed types and axioms](evidence/clean414/CheckTOPP27.txt) use only `propext`, `Classical.choice` and `Quot.sound`.

**Lean 4.35.0.** The [independent kernel replay](evidence/clean435/replay/replay.txt) checked 14,468 declarations, including 8,493 theorems and all eight entry points. It traversed 45,864 constants and found only the three allowed axioms. Every one of the 58 units included private proof terms. The [external test](evidence/clean435/replay/raw/RawSignature.lean) was [accepted in both directions](evidence/clean435/replay/raw/raw.json). See the [named results](evidence/clean435/logs/PolyHexPart051.txt), [explicit geometry](evidence/clean435/logs/PolyHexPart052.txt) and [independent signature output](evidence/clean435/logs/PolyHexPart053.txt).

The [complete port diff](evidence/clean435/source-review/port.diff) and [declaration audit](evidence/clean435/source-review/signatures.json) record the differences. The 34 review items comprise 20 import changes, five namespace changes, five changes to proof fields, two proved helper theorems, one specialized instance of an inherited group and one elaborator search budget. The four entry files and 58 protected definitions were unchanged. The independently compiled tests check that the cycle group, simplex map and selected list element retain their intended values by definitional equality. The trusted inputs include the Lean kernels and their respective external libraries. The [4.14](evidence/version414.json) and [4.35](evidence/version435.json) inventories document the library versions. External library objects were supplied by the corresponding caches.

To audit the saved records without recompiling Lean, run `python -B validation/receipts.py` from the supplement root after preparing the baseline. This compares module inventories, proof object digests, traces, axiom lists and the external tests. Use the two build commands above to reproduce the actual kernel checks.

## Review status

This work used OpenAI Codex (GPT-6) for proof development, verification scripts and exposition. The [public 4.14 supplement](https://github.com/lililii124/PolyHex-/tree/b8dfbced173762ce75dbd157c31b51e81ca2fcec/supplements/topp27) and [scope-review request](https://github.com/qunxingmath-org/qunxing-data/issues/10) are separate from a Qunxing desktop upload or a platform rerun. The match to the intended natural-language problem still needs external review. No priority, platform endorsement or independent peer review is claimed.
