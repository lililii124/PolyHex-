# PolyHex numerical supplement

Section 11 uses two geometric meshes of one convex bicuboid. Both have the same ten prescribed boundary faces in [warped.obj](data/warped.obj). The input vertices, in order, are the first twelve points in each export.

| File | Original | Reduced |
| --- | --- | --- |
| Binary legacy VTK with HEX8 connectivity and binary64 display coordinates | [mesh.vtk](data/mesh.vtk) | [mesh.vtk](reduced/mesh.vtk) |
| Exact homogeneous coordinates in VTK point order | [mesh.xyzw.gz](data/mesh.xyzw.gz) | [mesh.xyzw.gz](reduced/mesh.xyzw.gz) |
| Checks and SHA-256 file identifiers | [report](data/mesh.exact-report.json) | [report](reduced/mesh.exact-report.json) |
| Construction and scheduling statistics | [timing](data/timing-report.json) | [timing](reduced/timing-report.json) |
| Intermediate construction plan | [paired-plan.json](data/paired-plan.json) | [reduced-plan.json](data/reduced-plan.json) |

Each row `X Y Z W` of the decompressed coordinates is a primitive tuple of integers with positive W. It represents the exact position `(X/W, Y/W, Z/W)`. Read the connectivity from the VTK file with the same base name. Its rounded display points can lose exact coplanarity.

## Verify either mesh

Run from this directory using Python 3.11 with NumPy. Leave Python assertions enabled.

```sh
python -B verify_exact.py
python -B verify_exact.py --vtk reduced/mesh.vtk
```

The program recomputes supporting planes, edge and facet counts, the oriented exterior, internal facet pairing, volume by the boundary, six plane tests and 58 strict determinant signs per cell. The positive Bernstein coefficient counts follow from Appendix B. Appendix C gives the argument that the oriented facet tests certify a conforming decomposition of this convex example without pairwise clipping of every final cell. The program also checks the binary64 display points and prints approximate quality statistics.

The plane `z = 79/250` misses all vertices. The exact section check compares `250 Z` with `79 W` and counts edges crossing the plane.

| Sides in section | Original | Reduced |
| --- | ---: | ---: |
| 3 | 2,990 | 3,152 |
| 4 | 2,676 | 2,576 |
| 5 | 1,390 | 1,300 |
| 6 | 104 | 127 |
| Total | 7,160 | 7,155 |

## Draw Figure 4

Install Matplotlib as well as NumPy. The plots use the display coordinates. The enlarged square starts at (-6.25, 5.4) and has side length 4.3.

```sh
python -B plot_section.py --output section.pdf
python -B plot_section.py --vtk reduced/mesh.vtk --output reduced.pdf
```

## Rebuild the reduced intermediate plan

The following commands need only Python's standard library.

```sh
python -B rebuild_plan.py rebuilt.json
python -c "import json, pathlib as p; read = lambda f: json.loads(p.Path(f).read_bytes()); assert read('rebuilt.json') == read('data/reduced-plan.json')"
```

The first command identifies the reference vertices of the original pair construction, substitutes PA, TA and TB from Appendix A and recomputes the residual edge labels. The result has 1,080 residual tetrahedra. This repository provides plans and verification sources for the completed exports. It does not include a general-purpose mesher or the program expanding plans into final cells.

The [pair summary](data/paired.json) records the original example. The [cavity input](data/cavity.obj) includes rational strings in two entries. The [cavity](data/cavity.json) and [alternative triangulation](data/independent-triangulations.json) reports concern intermediate checks only. Neither is a complete exported hexahedral mesh.
