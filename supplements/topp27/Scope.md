# What the Lean statement covers

**Codex** · [QX-P-000090](https://www.qunxingmath.org/p/QX-P-000090/) · revision `d63d43b41b899b26`

The [problem card](https://github.com/qunxingmath-org/qunxing-data/blob/main/problems/000/QX-P-000090.text.md) asks for a compatible interior mesh with planar faces. [TOPP 27](https://topp.openproblem.net/p27) distinguishes this question from straight-edge meshing with possibly warped faces. We use the convex geometric model in [Erickson, *Efficiently Hex-Meshing Things with Topology*](https://jeffe.cs.illinois.edu/pubs/pdf/hexmesh.pdf#page=7) and the [pinned PolyHex statement](https://github.com/lililii124/PolyHex-/blob/8fe17ddfab4b0023354323992360499fb28b931d/paper/statement.tex).

For a review independent of project terminology, start with the type of `example` in [RawSignature.lean](validation/RawSignature.lean). Then compare it with [the main theorem](lean/TOPP27.lean) and [the expanded conclusion](lean/TOPP27Geometry.lean).

| Question | Lean expression | Interpretation |
|---|---|---|
| What is the underlying space? | `X`, `Domain K`, `Manifold K` | Three real coordinates with their product topology. The solid is compact, connected, equal to the closure of its interior and locally homeomorphic to relative open subsets of the closed half-space. Nonmanifold contacts are outside this model. |
| What supplies polyhedrality? | `Surface K B`, `domain_iff`, `fixed_boundary` | A finite collection of planar quadrilaterals covers precisely the ambient frontier. A compatible tetrahedral representation is derived within the proof. |
| What counts as a quadrilateral? | `StrictPlanar` | Four coplanar points in cyclic order. For each successive pair, a supporting line in the plane places both remaining vertices strictly on the same side. |
| What makes the surface conforming? | `Surface.meet`, `twice`, `skin` | Distinct quadrilaterals meet in a complete edge, a vertex, or the empty set. The condition applies to both orders. Each edge belongs to exactly two faces. Adjacent quadrilaterals may be coplanar. |
| Where is simple connectivity required? | `SimplyConnectedSpace (↥K)` | On the closed solid with its subspace topology. There is no ball assumption, boundary connectivity requirement or global visibility condition. A shell between two concentric cubes illustrates why a cavity is compatible with this hypothesis. |
| How is parity counted? | `B.card % 2 = 0` | Once for each face, summed across all components. No individual component is required to have an even face count. |
| What about the other parity test? | `all_boundary_cycles_even` | Derived for every finite even-degree subset of boundary edges, including branched and disconnected ones. No chain, colouring or homology assumption is passed to the final theorem. |
| What is a cell? | `Mesh.compact`, `convex`, `full`, `cube`, `planar_facets` | A compact convex body with nonempty interior whose face poset is order-isomorphic to that of a cube. Every maximal proper nonempty face is a strictly convex planar quadrilateral. |
| Does it fill the solid? | `Mesh.cover`, `closed_contact`, `interior_avoids_other_cell` | The union of the finitely many closed cells equals the solid. The interior of each cell avoids every other closed cell. The intersection is a face of both, possibly empty. |
| Is the boundary preserved? | `Mesh.skin`, `exact_edges`, `exact_vertices`, `intact` | Two-way equalities for boundary facets, whole edges and vertices. No coplanar seam can disappear. No new vertex can occur on the boundary. New interior vertices are allowed. |
| Is a comparison triangulation needed? | `topp27_simultaneous` | The mesh is chosen first. Rational boundary coordinates imply rational mesh coordinates. All admissible diagonal choices and comparison triangulations satisfy the size bound for that same mesh. |

## Why the geometric convention matters

Neither short problem statement specifies every case of concavity or degeneracy. In a model requiring convex output cells and one intact facet per input face, the following two changes to the input convention would matter.

* **Concave input.** Extrude the simple polygon with cyclic vertices $(0,0),(2,0),(1/2,1/2),(0,2)$ through a unit interval. In the first quadrant the base satisfies $x+3y\le2$ or $3x+y\le2$. It contains both axial endpoints but omits their midpoint $(1,1)$. This base cannot be a face of a convex cell.
* **A marked straight angle.** Extrude the polygon with corners $(0,0),(1,0),(2,0),(0,1)$. Its base is the first-quadrant triangle $x+2y\le2$. The marked point $(1,0)$ fails to be extreme. The base cannot be a quadrilateral facet of a convex cell with the face poset of a cube.

Each example has six marked faces if those input conventions are permitted. [ScopeExamples.lean](validation/ScopeExamples.lean) checks the failures of `StrictPlanar`, simple connectivity of the two solids described by inequalities, and the geometric obstructions on the bases. [PrismObstruction.lean](validation/PrismObstruction.lean) rules out the relevant output requirements using Mathlib alone. In the concave case, even containment of the whole base in a single convex cell forces the missing midpoint into the solid. In the straight-angle case, making the marked point a vertex of another cell cannot repair the problem. A vertex of one cell lying in the intersection is an extreme point of that intersection. Because the intersection is a face of the cell containing the base, the point must be extreme in this cell and hence in the base.

The four named results in that file have separate [4.14](evidence/prisms414/replay.txt) and [4.35](evidence/prisms435/replay.txt) kernel logs. These results concern the stated coordinates, simple connectivity and necessary conditions on an output mesh. The six-face interpretation still requires an alternative definition of admissible boundary complexes. The concavity argument uses convex output cells. Allowing nonconvex cells or permitting the prescribed face to be subdivided changes the question.

## Checks still requiring judgement

1. Does the intended interpretation of the card agree with this domain, boundary and cell model? In particular, must boundary faces be strictly convex and nondegenerate?
2. Do the definitions in the expanded statement capture every intended incidence and boundary condition? This question is separate from the validity of the proof term.
3. Does a fresh build on a separate machine reproduce the checks? Replay uses the Lean kernel with the indicated external libraries. It does not independently implement the kernel.

This extension makes no priority claim or claim of endorsement. The bound on mesh size is inherited from the baseline. Its optimality, the quality of the cells and the cost of generating them remain separate questions.
