# PolyHex supplement on minimum mesh sizes

[Two-page mathematical note](PolyHex-Minima.pdf) · [LaTeX](PolyHex-Minima.tex) · [Lean statement](MeshMinima.lean) · [Expanded formula](CheckMinima.lean) · [Combined replay](kernel-replay.txt)

This anonymous supplement builds on [PolyHex v1.2.0](https://github.com/lililii124/PolyHex-/tree/v1.2.0), commit `8fe17ddfab4b0023354323992360499fb28b931d`. It leaves the original theorem, library and release unchanged. The supplement was developed with AI assistance.

## What is proved

Let $K$ be a compact, connected, embedded polyhedral three-manifold in three-space. Its entire boundary is tiled face to face by strictly convex planar quadrilaterals with rational vertices. Assume the [two conditions of Theorem 1](../../README.md#polyhex).

* $T_{\ast}$ minimizes the number of tetrahedra over all choices of one diagonal per boundary quadrilateral. No other boundary changes are allowed. Interior vertices may have arbitrary real coordinates.
* $H_{\mathbb R}$ and $H_{\mathbb Q}$ minimize the number of convex hexahedra with real and rational vertices, respectively. Both problems preserve every original quadrilateral and every boundary edge, including coplanar seams.

$$
\frac{T_{\ast}}{6}\ \le\ H_{\mathbb R}\ \le\ H_{\mathbb Q}\ \le\ 385\,568\,T_{\ast}.
$$

Consequently $H_{\mathbb Q} \le 2\,313\,408\,H_{\mathbb R}$.

The Lean proof establishes attainment of all three minima using `IsLeast`. In particular, the lower bound uses real division. No assertion of sharpness or equality of the two hexahedral minima is made.

For the lower bound a single boundary diagonal assignment can be chosen before the hexahedral mesh is supplied. This quantifier order is explicit in `pulling_diagonals`. The proof does not give the same factor for every arbitrary preassignment. The [original comparison](https://github.com/lililii124/PolyHex-/blob/v1.2.0/paper/consequences.tex) uses an interior point and a factor of twelve for that case. The method of pulling triangulations is standard. The references and a geometric proof are on page two of the note.

## Proof map

| File | Main step |
|---|---|
| [PullBase](PullBase.lean) | A global well-order supplies a coherent choice of extreme vertices. |
| [PullQuad](PullQuad.lean) | The two triangles on a quadrilateral use the diagonal through its chosen vertex. |
| [PullCover](PullCover.lean) | Three closed cones from a corner cover the cell, including the boundary rays. |
| [PullContact](PullContact.lean) | The intersection of pulled simplices is exactly the convex hull of their common vertices. |
| [PullSkin](PullSkin.lean) | Keep one representative of each geometric tetrahedron and recover the exact boundary triangles. |
| [PullMesh](PullMesh.lean) | Construct a compatible comparison with at most six tetrahedra per cell, using a single boundary assignment for every mesh. |
| [MeshMinima](MeshMinima.lean) | Combine the lower bound, inclusion of rational meshes and the published joint construction bound. |

The supplement's main result is `PolyHex.Prescribed.Unnumbered.minimum_sandwich`. The client [CheckMinima](CheckMinima.lean) expands the cycle assumptions and size sets and expresses the entire comparison over the reals. It separately checks equal attainable tetrahedron counts for rational and real vertices at each diagonal assignment. The client imports the completed proof and supplies no hypotheses to it.

## Verification

Use Python 3.11, Lean 4.14.0 and a built Mathlib v4.14.0 checkout. The [base instructions](../../formal/README.md) describe the setup. The required v1.2.0 proof sources are included in this repository. Run the following command from the **repository root** with the appropriate Mathlib path.

```sh
python -B supplements/minima/verify_minima.py --base . --mathlib /path/to/mathlib4 --lean lean -j 3
```

By default the script checks the base hashes, builds all 519 base modules and the seven supplemental modules from source in a temporary directory, compiles the separate client and runs the pinned kernel replay program with only external libraries on its initial search path. The final transcript must match [kernel-replay.txt](kernel-replay.txt). The [SHA-256 manifest](SHA256SUMS) covers the supplement files.

For a faster check using an existing v1.2.0 object directory, append `--objects /path/to/olean`. This reuses the base objects while rebuilding the supplement. Add `--extension-only` to limit the replay to the seven supplemental modules. The latter mode loads the base library as imports.

The recorded combined replay used the previously built v1.2.0 base objects with matching sources and seven newly compiled modules. The [extension check](extension-check.txt) used a separate clean build of those seven modules and replayed their declarations against the base library. The [client transcript](client-check.txt) records the two extra checks. These checks concern the stated Lean propositions and their dependencies. They do not establish priority, optimal constants or an engineering quality guarantee.
