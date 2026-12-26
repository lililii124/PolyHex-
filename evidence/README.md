# PolyHex numerical supplement

This package accompanies the internal review manuscript *Geometric Hexahedral Meshing with a Prescribed Quadrilateral Boundary*. It contains the completed example in Section 11 and the data used to draw Figure 4.

- `data/warped.obj` lists the original boundary vertices and faces.
- `data/mesh.vtk` contains VTK legacy binary HEX8 connectivity and double-precision display coordinates.
- `data/mesh.xyzw.gz` contains one primitive integer row `X Y Z W` per point, in VTK order. The exact position is the triple `(X/W, Y/W, Z/W)` with positive denominator.
- `data/mesh.exact-report.json`, `data/timing-report.json` and `data/paired.json` record the original read-back, construction and scheduling checks.
- `data/cavity.obj` uses rational coordinate strings for two entries. `data/cavity.json` and `data/independent-triangulations.json` report the additional intermediate checks. Those two tests end before full hexahedron export.

## Read the exported mesh

Use Python 3.11 with NumPy installed. Run the commands from the directory containing this file. Keep Python assertions enabled.

```sh
python -B verify_exact.py
```

The program reads the original boundary, VTK connectivity and integer positions. It checks the correspondence with the display coordinates, supporting planes of the example, the volume from the boundary, oriented face incidence, planarity and the signed determinant tests of Appendix B. It prints the results and floating-point quality estimates. The original reports are left unchanged. The program is specific to this convex example and does not make a pairwise intersection test of the entire final mesh.

## Recreate the section

Install Matplotlib in the same environment, then run the following command.

```sh
python -B plot_section.py --output section.pdf
```

The section is drawn directly from the displayed HEX8 coordinates at z = 0.316. The enlarged square has lower left corner (-6.25, 5.4) and side length 4.3. No authoring project or network access is needed once the Python packages are installed.
