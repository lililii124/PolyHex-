# PolyHex

**Geometric Hexahedral Meshing with a Prescribed Quadrilateral Boundary**

[Read the 32-page manuscript](PolyHex.pdf) · [LaTeX](paper/PolyHex.tex) · [Exact meshes](evidence/README.md) · [Verification programs](checks/) · [Lean proofs](formal/README.md)

Can a solid be filled with convex hexahedra while keeping every prescribed boundary quadrilateral intact?

Theorem 1 proposes a constructive answer for compact, connected polyhedral three-manifolds embedded in three-dimensional space. The entire boundary must be tiled face to face by strictly convex planar quadrilaterals. The construction permits interior vertices. It preserves each boundary edge and face, including coplanar seams.

The proposed necessary and sufficient conditions are the two known topological ones.

1. The total number of boundary quadrilaterals is even.
2. Every mod-two cycle of boundary edges that bounds a two-chain in the solid has even length.

**Review status.** This anonymous manuscript awaits independent mathematical review. The general proof is in Sections 1–9. The worked examples use the separate construction in Section 10. Lean verifies selected results. A full formalization of Theorem 1 remains open in this project. Section 12 describes the use of AI assistance.

## Version records

| Release | PDF record | Contents |
| --- | --- | --- |
| [v1.0.0](https://github.com/lililii124/PolyHex-/releases/tag/v1.0.0) | PH-001 · 23 pages | Original argument, first bicuboid mesh and checks |
| [v1.1.0](https://github.com/lililii124/PolyHex-/releases/tag/v1.1.0) | PH-002 · 32 pages | Revised proofs, two exact meshes, additional size bounds and Lean modules |

Each release pairs the PDF with a SHA-256 record and a tagged source tree. These records identify the public versions. They do not certify authorship, priority or mathematical correctness.

## What changed in the revision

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

Use NumPy for the two full exports and Lean 4.14.0 for the six formal modules.

```sh
python -B evidence/verify_exact.py
python -B evidence/verify_exact.py --vtk evidence/reduced/mesh.vtk
python -B formal/check.py --verbose
```

See the [numerical supplement](evidence/README.md) for the cut plots, exact coordinates and construction plans. The [formal supplement](formal/README.md) lists the 61 selected declarations by module and explains the remaining hypotheses.

## Build the manuscript

Use pdfLaTeX with English Babel, AMS math and theorem support, kpfonts, microtype, geometry, xcolor, booktabs, graphicx, caption, fancyhdr, TikZ and hyperref. The figures and bibliography are included. The build needs no shell escape.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
```

The result is `paper/PolyHex.pdf`. PDF metadata can differ between builds. For the exact distributed bytes use the PDF attached to the desired release.
