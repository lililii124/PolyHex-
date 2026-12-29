# PolyHex

**Geometric Hexahedral Meshing with a Prescribed Quadrilateral Boundary**

[Read the 32-page manuscript](PolyHex.pdf) · [LaTeX](paper/PolyHex.tex) · [Minimum mesh sizes](supplements/minima/) · [Exact meshes](evidence/README.md) · [Verification programs](checks/) · [Lean proofs](formal/README.md)

Can a solid be filled with convex hexahedra while keeping every prescribed boundary quadrilateral intact?

Theorem 1 gives a constructive answer for compact, connected polyhedral three-manifolds embedded in three-dimensional space. The entire boundary must be tiled face to face by strictly convex planar quadrilaterals. The construction permits interior vertices. It preserves each boundary edge and face, including coplanar seams.

A mesh exists if and only if both conditions hold.

1. The total number of boundary quadrilaterals is even.
2. Every mod-two cycle of boundary edges that bounds a two-chain in the solid has even length.

For **simply connected** solids, the second condition holds automatically, even when the boundary has several components. The [TOPP 27 supplement](supplements/topp27/) proves that every even-degree subset of boundary edges has even size. It includes the [Lean theorem](supplements/topp27/lean/TOPP27.lean), [geometric scope](supplements/topp27/Scope.md) and [replay instructions](supplements/topp27/README.md#reproduce-from-source).

## Lean proof of Theorem 1

[Download the proof package](https://github.com/lililii124/PolyHex-/releases/download/v1.2.0/PolyHex-Lean-v1.2.0.zip) · [Proof guide](formal/STATUS.md) · [Formal statement](formal/TheoremOne.lean) · [Proof](formal/PrescribedBoundary.lean) · [Kernel replay](kernel-replay.txt)

Lean 4.14.0 checks the following closed proof. The theorem covers exact boundary preservation, rational output for rational input and a uniform linear bound.

```lean
import PrescribedBoundary

example : PolyHex.Prescribed.TheoremOne :=
  PolyHex.Prescribed.prescribed_boundary

#print axioms PolyHex.Prescribed.prescribed_boundary
```

[The joint bound](formal/BoundaryJoint.lean) gives a single mesh with **H ≤ 385568 T** for every compatible comparison triangulation with T tetrahedra. The mesh can be chosen rational when the boundary vertices are rational. The comparison triangulation itself can have irrational interior vertices. This bound concerns existence and carries no mesh quality guarantee.

The [audit](formal/audit-report.json) covers 519 modules and 3,780 explicit declaration checks. A separate [kernel replay](KernelReplay.lean) checks 13,778 distinct logical declarations, including 8,175 theorem declarations. The transitive axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

To rebuild the proof and compare the results with the published records, install Python 3.11, Lean 4.14.0 and the matching Mathlib v4.14.0 exports. Follow the [setup guide](formal/README.md) and run this command from the project root.

```sh
python -B replay_targets.py --mathlib /path/to/mathlib4 --lean lean -j 3
```

**Review status.** The mathematical text of the paper, including its account of the original six Lean modules, predates this formal proof. The proof and verification tools were developed with AI assistance. Independent review of the translation into Lean, mathematical context and originality remains welcome. Sections 1–9 give the general construction. Section 10 treats the worked examples separately. Section 12 describes AI assistance with the manuscript.

## Minimum mesh sizes

[Two-page note](supplements/minima/PolyHex-Minima.pdf) · [Lean proof](supplements/minima/MeshMinima.lean) · [Expanded statement](supplements/minima/CheckMinima.lean) · [Reproduction guide](supplements/minima/README.md#verification)

Suppose the quadrangulation satisfies both conditions above and every boundary vertex has rational coordinates. Let $H_{\mathbb R}$ and $H_{\mathbb Q}$ be the minimum numbers of hexahedra with real and rational vertices, respectively. Both meshes preserve the original quadrilaterals. Let $T_{\ast}$ be the minimum number of tetrahedra when each boundary quadrilateral may be split along either diagonal, with no other boundary changes. Then

$$
\frac{T_{\ast}}{6}\ \le\ H_{\mathbb R}\ \le\ H_{\mathbb Q}\ \le\ 385\,568\,T_{\ast}.
$$

A single vertex order selects compatible diagonals across the mesh. In each cell, exactly three facets omit its least vertex. Joining that vertex to the two triangles on each of those facets gives six tetrahedra. The [manuscript's factor of twelve](paper/consequences.tex#L3-L24) covers **arbitrary preassigned diagonals**.

The [combined kernel replay](supplements/minima/kernel-replay.txt) covers the 519 base modules and seven additional modules, with 8,212 theorem declarations in total. The supplement is available in this repository separately from the v1.2.0 release.

## Supplementary constructions

The [Relay and Axis supplement](supplements/relay/) gives two smaller meshes of the warped bicuboid. Both retain the ten prescribed quadrilaterals. The [latest construction](supplements/relay/Axis.md) uses **4,024 convex hexahedra** and has an [exact streaming verification record](supplements/relay/axis-report.json). The [5,982-cell construction](supplements/relay/Relay.md) is also reproducible. Each minimum is restricted to its stated template family.

For general inputs the [proposed estimate](supplements/relay/Pure.md) is $H\le26\,799T+607F$, with $F$ prescribed quadrilaterals. The [new Lean file](supplements/relay/PrismCounts.lean) checks counting inequalities under explicit hypotheses. The new geometric arguments remain open for review. The formal results and releases above are unchanged.

## Scope of the formal statement

The additional [scope checks](CheckScope.lean) are a client of the 519-module proof library. Running `replay_targets.py` checks the [recorded output](scope-checks.txt). The v1.2.0 proof ZIP preserves the earlier verified snapshot of the same library.

| Question | What the Lean declarations establish |
| --- | --- |
| Is a special tetrahedralization supplied? | [Every diagonal assignment](CheckScope.lean#L16) admits a conforming triangulation from the domain and surface alone. [The construction](formal/BoundaryStart.lean#L62) starts from a refinement and removes extra boundary vertices. The parameter T occurs in the size comparison. |
| Which solids are covered? | [Domain](formal/Prescribed.lean#L54) and [Surface](formal/BoundaryPolyhedral.lean#L26) allow nonconvex solids, handles, cavities and several boundary components. K itself is connected. Each boundary edge has two incident faces, as required of a closed surface quadrangulation. |
| Can there be gaps or overlapping cells? | [The explicit criterion](CheckScope.lean#L45) states equality of K and the union of the closed cells. For distinct cells A and D, the interior of A is disjoint from all of D. A nonempty intersection must be one whole face of both cells. |
| Are coplanar seams preserved? | [Boundary vertices, edges and facets](formal/BoundaryFiniteSkin.lean#L57) are preserved as geometric sets. A prescribed edge cannot acquire a vertex in its relative interior, even if the incident facets are coplanar. |

The [cycle test](formal/BoundaryCycleClass.lean) ranges over the entire boundary, so a single cycle may use edges on different components. The [homology formulation](formal/HomologyTheorem.lean) uses the kernel of the first singular boundary map modulo the image of the second over the two-element field.

## Version records

| Release | Record | Contents |
| --- | --- | --- |
| [v1.2.0](https://github.com/lililii124/PolyHex-/releases/tag/v1.2.0) | PH-003 · Lean proof | Theorem 1, equivalent geometric and homology formulations, rational size bound and kernel replay |
| [v1.1.0](https://github.com/lililii124/PolyHex-/releases/tag/v1.1.0) | PH-002 · 32 pages | Revised proofs, two exact meshes, additional size bounds and six Lean modules |
| [v1.0.0](https://github.com/lililii124/PolyHex-/releases/tag/v1.0.0) | PH-001 · 23 pages | Original argument, first bicuboid mesh and checks |

PH-003 records the formal proof of PH-002. The PDF in the v1.2.0 release is byte-for-byte identical to the v1.1.0 manuscript. The [current PDF](PolyHex.pdf) updates the running headers and links the title page to [TOPP Problem 27](https://topp.openproblem.net/p27) and the [Lean supplement](supplements/topp27/). The mathematical text is unchanged. The SHA-256 records identify specific versions. They do not establish authorship or academic priority.

## What changed in the v1.1.0 manuscript

- **Sections 5.2 and 9** separate contacts inside one parent from contacts between parents. The residual tetrahedra are mapped to physical space before assigning shared weights. The gluing argument uses the final common subdivisions.
- **Sections 9–10** compare the minimum mesh sizes, derive a uniform bound for subdivided cubes and give an explicit bound of 16,108 cells per boundary face for an even quadrangulation with a strict kernel point.
- **Section 11 and Appendix A** provide seven finite lists, two full meshes and the counts behind the bounds.
- **Appendices B and C** prove a Jacobian sign criterion and explain how oriented facets certify a completed convex example.

## A bicuboid with a nonplanar waist

![Section of the original mesh at z = 0.316 with an enlarged detail at right](paper/figures/section.png)

Both meshes preserve the same [12 vertices and 10 boundary faces](evidence/data/warped.obj). Figure 4 compares the two sections. The smaller construction uses 51.13% fewer cells.

| Measured quantity | [Original](evidence/data/) | [Reduced](evidence/reduced/) |
| --- | ---: | ---: |
| Hexahedra | 329,640 | 161,080 |
| Vertices | 347,044 | 169,204 |
| Interior face pairs | 988,915 | 483,235 |
| Exterior faces | 10 | 10 |
| Exact volume by boundary | 4186/3 | 4186/3 |
| Cells intersected at z = 79/250 | 7,160 | 7,155 |
| Minimum scaled corner Jacobian, approximate | 2.78 × 10⁻⁸ | 5.79 × 10⁻⁸ |

Many elements are severely distorted. These are existence constructions. They give neither a uniform quality guarantee nor a prescribed structured block layout. The counts are upper bounds.

## Reproduce the checks

Run these commands from the repository root using Python 3.11 with assertions enabled. The first five programs use only the standard library.

```sh
python -B checks/verify_arithmetic.py
python -B checks/verify_tables.py
python -B checks/verify_contacts.py
python -B checks/verify_interfaces.py
python -B checks/verify_jacobian.py
```

The table checker tests 46,397 pairs of tetrahedra after temporary coning. The contact checker keeps the frusta whole and checks four reference configurations. The interface tests include the cube, an intermediate triangular contact, incompatible projected midpoints and two solid tori. The Jacobian test compares 1,512 integer coefficients.

Use NumPy for the two full exports. The original six modules require Lean 4.14.0. The complete proof also needs Mathlib v4.14.0.

```sh
python -B evidence/verify_exact.py
python -B evidence/verify_exact.py --vtk evidence/reduced/mesh.vtk
python -B formal/check.py --verbose
python -B formal/audit.py --mathlib /path/to/mathlib4 -j 3 --compare formal/audit-report.json
```

See the [numerical supplement](evidence/README.md) for the cut plots, exact coordinates and construction plans. The [formal supplement](formal/README.md) gives the build instructions and scope of the kernel checks.

## Build the manuscript

Use pdfLaTeX with English Babel, AMS math and theorem support, kpfonts, microtype, geometry, xcolor, booktabs, graphicx, caption, fancyhdr, TikZ and hyperref. The figures and bibliography are included. The build needs no shell escape.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
```

The result is `paper/PolyHex.pdf`. PDF metadata can differ between builds. For the exact distributed bytes use the PDF attached to the desired release.
