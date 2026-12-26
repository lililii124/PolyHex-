# PolyHex

**Geometric Hexahedral Meshing with a Prescribed Quadrilateral Boundary**

[Read the paper (PDF, 23 pages)](PolyHex.pdf) · [LaTeX source](paper/PolyHex.tex) · [Checks](checks/) · [Numerical example](evidence/) · [Download all files](https://github.com/lililii124/PolyHex-/archive/refs/heads/main.zip)

Can a solid be filled with convex hexahedra while keeping every prescribed boundary quadrilateral intact? This manuscript proposes a constructive answer for compact, connected polyhedral three-manifolds embedded in three-dimensional space. Boundary faces must be strictly convex planar quadrilaterals meeting face to face. Interior vertices are allowed.

**Review status.** This is the anonymous review manuscript dated 26 December 2026. The proposed proof awaits independent mathematical assessment. The computational checks cover specific constructions and examples. Page 20 describes the use of AI assistance and the scope of the internal review.

## Reading guide

| Pages | What to check |
| --- | --- |
| 1–2 | Hypotheses of Theorem 1, the parity and homology conditions, and the simply connected case |
| 3–9 | Boundary-preserving tetrahedralization, face pairing and the geometry of the connecting chains |
| 10–15 | Reflection filling, local compatibility of weights and the proof of conformity |
| 15–18 | A second construction for spherical boundaries and two size bounds for convex bicuboids |
| 18–20 | Numerical evidence, limitations and reproducibility |
| 21–23 | Finite triangulations, the Jacobian sign test and references |

## A worked example

![Plane section of the hexahedral mesh through a convex bicuboid, with an enlarged detail on the right](paper/figures/section.png)

Figure 4 shows a plane cut through 7,160 hexahedra of the [exported mesh](evidence/data/mesh.vtk). The full example has 329,640 hexahedra, 988,915 pairs of internal faces and all ten original exterior quadrilaterals. The smallest scaled corner Jacobian is approximately 2.78 × 10⁻⁸. Many cells are severely distorted. The construction gives no uniform quality bound or prescribed structured block layout.

The [numerical supplement](evidence/README.md) includes the [original boundary](evidence/data/warped.obj), [exact rational coordinates](evidence/data/mesh.xyzw.gz), [read-back report](evidence/data/mesh.exact-report.json) and programs to verify the example and reproduce the section.

## Build the paper

Use pdfLaTeX with a current MiKTeX or TeX Live installation. Required packages include English Babel, AMS math and theorem support, kpfonts, microtype, geometry, xcolor, booktabs, graphicx, caption, fancyhdr, TikZ and hyperref. No shell escape or program-generated bibliography is needed. The three diagrams are TikZ sources. The section through the mesh is supplied as a ready-to-include vector PDF.

From the directory containing this file, run the following commands. Repeat the final pass if LaTeX reports unsettled cross-references.

```sh
cd paper
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
pdflatex -interaction=nonstopmode -halt-on-error PolyHex.tex
```

The resulting file is `paper/PolyHex.pdf`. The review copy at the project root was built from this source.

## Recheck the arithmetic and finite tables

Use Python 3.11 with its standard library, keeping assertions enabled. Run from the directory containing this file.

```sh
python -B checks/verify_arithmetic.py
python -B checks/verify_tables.py
```

The scripts check the aperture, the two turns, the planar template and the finite T0 and P0 tables. The table check includes all 17,461 pairs of tetrahedra after temporary coning. These tests concern specific calculations in the manuscript. The proof of Theorem 1 is independent of both tables and both scripts.

## Verify the exported mesh

The following commands use Python with NumPy for the mesh check and Matplotlib for the section plot.

```sh
cd evidence
python -B verify_exact.py
python -B plot_section.py --output section.pdf
```
