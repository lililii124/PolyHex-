# The prescribed boundary theorem in Lean 4.14.0

The proof of [Theorem 1 of the anonymous manuscript](../paper/statement.tex)
ends in [PrescribedBoundary.lean](PrescribedBoundary.lean). The declaration
`PolyHex.Prescribed.prescribed_boundary` has type
`PolyHex.Prescribed.TheoremOne` with no arguments. Its proof supplies
sufficiency, rational existence and a single integer constant for all
admissible comparison triangulations. The reverse implication comes from
`only_if` via `remaining.mpr`.

```lean
import PrescribedBoundary

example : PolyHex.Prescribed.TheoremOne :=
  PolyHex.Prescribed.prescribed_boundary
```

## Where to check each assertion

| Assertion | Lean entry point |
| --- | --- |
| Original target, rational and linear quantifiers | [TheoremOne, RationalClaim, LinearClaim](TheoremOne.lean) |
| Necessary direction from an actual mesh | [necessity](Prescribed.lean) |
| Prescribed diagonal triangulation constructed from the domain and grid | [fixed_boundary](BoundaryStart.lean) |
| Mesh from an arbitrary compatible triangulation | [construct](PrescribedBoundary.lean) |
| Full theorem with unordered edges and cube face lattices | [cycle_lattice_boundary](PrescribedBoundary.lean) |
| Full theorem using the singular homology quotient | [homology_boundary](SimultaneousBoundary.lean) |
| Equivalent input and output using finite sets of geometric objects | [Unnumbered.statement_iff and Unnumbered.prescribed](BoundaryUnnumbered.lean) |
| Rational vertices and the bound for the same mesh | [construct_joint](SimultaneousBoundary.lean) |
| One mesh satisfying the bound for all comparison triangulations | [Unnumbered.simultaneous](BoundaryJoint.lean) |
| Nonempty instance with the edge condition checked by coloring the cube | [CubeExample.prescribed_instance](CubePrescribed.lean) |

The 343 modules from local revision 5, including the original target and
the input and output definitions, are preserved byte for byte. The paper
and the old source comments describe the state at the time they were written.
Conditional reductions from earlier stages remain available as lemmas.
The proof term in [PrescribedBoundary](PrescribedBoundary.lean) has no
local construction parameter.

## Comparison with the manuscript

* **Domain.** [Prescribed](Prescribed.lean) uses real three-space
  `Fin 3 → ℝ`. The domain is compact, connected, equal to the closure of
  its interior, and locally homeomorphic to relative open sets of a closed
  half-space. [BoundaryPolyhedral](BoundaryPolyhedral.lean) proves
  `domain_iff` in the presence of the prescribed grid. The alternative
  presentation requires connectedness, the same manifold charts and a
  finite union of full tetrahedra. The union need not be a triangulation.
  In particular regular closedness follows in this presentation.
  The domain need not be convex, simply connected or have connected boundary.
* **Quadrangulation.** [StrictQuadrangle](StrictQuadrangle.lean) proves
  equivalence with a coplanar ordered quadruple whose other two corners
  are strictly on one side of each edge line in the plane. The [surface
  description](BoundaryPolyhedral.lean) requires full coverage of the frontier,
  intersections only in a common vertex or edge for distinct intersecting
  quads, and two incident faces per edge, as in a quadrangulation of a
  closed surface. Coplanar neighboring faces are permitted. The two-face
  incidence rule is part of this closed surface mesh definition. Deriving
  that rule separately from general manifold topology is outside this proof.
  [BoundaryQuadGrid](BoundaryQuadGrid.lean) obtains the edge numbering.
* **Cycles.** The mod-two test ranges over the whole boundary, including
  cycles with pieces in different components. [CycleEdges](CycleEdges.lean)
  and [BoundaryCycleClass](BoundaryCycleClass.lean) relate masks to finite
  sets of unordered endpoint pairs. A cycle has even degree at every
  vertex. Its class vanishes precisely when its chain is a boundary.
  [SingularChains](SingularChains.lean), [SingularBoundary](SingularBoundary.lean)
  and [SingularHomology](SingularHomology.lean) use finitely supported
  functions over `ZMod 2`, continuous paths and continuous triangles on the
  standard simplex. They give the quotient of the kernel of the first
  boundary by the image of the second. This is a direct chain definition.
  No comparison with the categorical singular homology functor is needed.
* **Hexahedra.** The [finite mesh](BoundaryFiniteMesh.lean) consists of
  compact convex bodies with face posets order-isomorphic to that of the
  unit cube. The bodies cover K and each pair meets in a face of each,
  allowing an empty intersection. The external facets are precisely the
  given quadrangles. [CubePosetConverse](CubePosetConverse.lean) and
  [CubeMeshIff](CubeMeshIff.lean) justify the indexed representation.
  [BoundaryFiniteSkin](BoundaryFiniteSkin.lean) proves nonempty interiors,
  strictly convex planar facets, closed contacts, the exact boundary
  vertices and edges, and absence of mesh vertices inside prescribed edges.
* **Size.** [BoundaryFiniteTets](BoundaryFiniteTets.lean) describes the
  comparison triangulation by a finite set of nondegenerate tetrahedra.
  Intersections are exactly the convex hulls of the common vertices.
  The outer triangles are precisely the two halves of each prescribed
  face. The theorem produces its own comparison triangulation for the
  two existence clauses. Any compatible triangulation may serve for the
  size comparison, whether or not its interior vertices are rational.

## Proof dependencies

### Necessity and extension

1. [Necessity](Necessity.lean) counts facet occurrences to give
   `6*H = 2*I + F`. [ExactSkin](ExactSkin.lean) proves the reverse
   boundary inclusions, including the exclusion of extra boundary edges.
2. [Cubical](Cubical.lean) and [Stars](Stars.lean) transfer corner information
   through intersections. A finite open cover gives a uniform distance
   at which the edge differences close on small triangles. The construction
   does not require a global coloring of mesh vertices.
3. [Dyadic](Dyadic.lean), [SingularEdge](SingularEdge.lean) and
   [SingularNecessity](SingularNecessity.lean) pull this local condition back
   through arbitrary continuous singular triangles. Uniform continuity and
   finiteness of a chain give one depth of subdivision. The mod-two sums
   telescope, with value one on each original whole edge.
4. [Oriented](Oriented.lean) proves equivalence between directed path counts
   and unsigned tests using explicit degenerate triangles to correct reversal.
5. [BitExtension](BitExtension.lean) extends a consistent partial linear
   functional on a space of bits by a maximality argument.
   [Extension](Extension.lean) uses path tests as coordinates. Evenness of
   every bounding boundary chain is exactly the consistency condition.
   [Charts](Charts.lean) deduces local labels on every convex patch, agreement
   up to a common flip on intersections, alternating base labels and zero on
   either diagonal. This route uses classical choice.
6. [TriangleSystem](TriangleSystem.lean), [FromSingular](FromSingular.lean)
   and [Cochains](Cochains.lean) give a second route for a supplied finite
   table of triangles. [KernelMarks](KernelMarks.lean) characterizes the
   cycle test via boundary graph bipartiteness for domains with an open kernel.

### Recovering the prescribed triangulation

1. [TrianglePlanes](TrianglePlanes.lean), [PlaneCut](PlaneCut.lean) and
   [CutGrid](CutGrid.lean) form a finite arrangement that records the supporting
   plane and three side inequalities of each prescribed triangle. This retains
   seams even in a common plane. [RationalVertex](RationalVertex.lean) gives
   rational vertices for rational data.
2. [FlagCover](FlagCover.lean), [FlagContact](FlagContact.lean) and
   [FlagPurity](FlagPurity.lean) use chains of nested faces with canonical
   centers. The full-dimensional simplices cover the solid. The theorem
   [`initial`](InitialGrid.lean) at this point only gives a [refinement](Refinement.lean).
3. [IncidentQuad](IncidentQuad.lean) classifies every extra boundary vertex.
   [WedgeKernel](WedgeKernel.lean) and [StarVisibility](StarVisibility.lean)
   give an open set of viewpoints for the entire closed star through that
   vertex. This includes flat seams and reflex edges. A rational viewpoint
   may be taken arbitrarily close to the old vertex.
4. [StarSurface](StarSurface.lean) identifies the boundary of the star.
   [ExtractFan](ExtractFan.lean) restricts its exposed part to each incident
   prescribed triangle. [PlanarRays](PlanarRays.lean) and
   [PlanarSides](PlanarSides.lean) prove radial uniqueness and the segment
   description of the old rim.
5. The proof of [`planar_removal`](BoundaryStart.lean) uses a lifting
   construction. [RimHeight](RimHeight.lean) builds supporting functions for
   all rim pieces through the point to delete at height zero.
   [PerturbHeight](PerturbHeight.lean) preserves these supports while removing
   degeneracies. [LowerHull](LowerHull.lean) covers the convex hull of the
   sites by lower triangles. [VisibleLower](VisibleLower.lean) selects those
   whose supporting functions have strictly positive value at the deleted
   point. Comparison along rays gives exactly the possibly nonconvex fan.
   An interior point of each old segment forces both endpoints into one
   selected triangle. Auxiliary heights need no rationality because only old
   planar vertices are used.
6. [SeamPair](SeamPair.lean) identifies the two surviving ends of a seam.
   [PlanarReduction](PlanarReduction.lean) glues the planar pieces to the
   unchanged opposite faces. [StarCone](StarCone.lean) and [Retile](Retile.lean)
   fill the star and prove all contacts with the unaffected cells.
   [Cleanup](Cleanup.lean) uses the cardinality of the set of extra boundary
   vertices as a strictly decreasing measure. [RecoverFacets](RecoverFacets.lean)
   proves exact recovery of both halves of every prescribed quadrilateral.

This proves the form of the triangulation lemma used in Theorem 1. It takes a
quadrangulation with chosen diagonals. The more general input consisting of an
arbitrary triangular boundary complex is outside this formal statement.
The special [kernel construction](KernelStart.lean) still gives exactly 2F
tetrahedra when its visibility hypothesis holds. The joint result below handles a supplied T even
when the comparison triangulation has irrational interior vertices.

### Coarse cells and face connectivity

[InsertGrid](InsertGrid.lean) inserts a diagonal midpoint, preserving its star
as a set. [SingletonPatch](SingletonPatch.lean) replaces the exposed fan by
the two original triangles. [PyramidPlacement](PyramidPlacement.lean) records
the precise tetrahedra after replacement. Existing cones over different
quadrilaterals are preserved and their apices remain distinct.
[PyramidBudget](PyramidBudget.lean) charges each cell according to its number
of boundary vertices. [PeakCount](PeakCount.lean) accounts separately for the
2F installed cones. The resulting bounds apply to actual cells.

[PeakSideFacets](PeakSideFacets.lean) proves that each pyramid has exactly one
quadrilateral base and four triangular lateral facets. [PeakIntersection](PeakIntersection.lean)
identifies the complete intersection of two different pyramids with the
intersection of their bases. [PeakExclusion](PeakExclusion.lean) excludes
another tetrahedron at the base diagonal. [PeakMixed](PeakMixed.lean)
handles both directions of contact with a remaining tetrahedron.

The [dual connectivity proof](DualConnectivity.lean) uses separation by
closed sets. Inside the solid, [ResidualKernel](ResidualKernel.lean) gives a
local kernel for the union of remaining tetrahedra. [ThinBarrier](ThinBarrier.lean)
excludes a local separation supported on finitely many lines. A predicate
constant across common triangular facets therefore agrees at every interior
contact. All four neighbors of a pyramid contain its apex. The predicate
extends consistently across that pyramid. [LocalExceptions](LocalExceptions.lean)
leaves only finitely many possible exceptions, and [Puncture](Puncture.lean)
uses the manifold charts to exclude separation at those points.

### Pairing on the geometric partition

1. [TreeParity](TreeParity.lean) toggles root paths to prescribe the parity
   at every vertex. [AttachedTree](AttachedTree.lean) applies this to the
   actual dual spanning tree with a leaf for each prescribed quadrilateral.
   The selected base edges are distinct by [SelectedEdges](SelectedEdges.lean).
   [RetainedPorts](RetainedPorts.lean) maps each retained incidence at a
   tetrahedron to its omitted vertex. The geometric neighbor uniqueness
   theorem makes this map injective. Evenness now gives degree 0, 2 or 4.
2. [ForestWalk](ForestWalk.lean) follows directed incidences by crossing
   the current edge and taking the matched turn. Once heights begin to
   increase they cannot decrease again. A rank proves termination.
   [ForestPairs](ForestPairs.lean) pairs the distinct terminal incidences.
   [ActualPaths](ActualPaths.lean) instantiates the forest on the retained
   geometric interfaces. [RouteFrames](RouteFrames.lean) gives the involution
   on boundary faces, two faces per path, and a common weight function for
   every tetrahedron and both pyramids on that path.
3. [CenterSplit](CenterSplit.lean), [CenterContact](CenterContact.lean),
   [CenterRegions](CenterRegions.lean) and [CenterSkin](CenterSkin.lean)
   prove that splitting selected tetrahedra into four cones preserves
   coverage, face contacts and the prescribed exterior. Rational vertices
   give rational centroids. [RoutePieces](RoutePieces.lean) assigns each
   retained incidence to its parent after splitting. A piece occupied by
   two incidences can only carry a single matched pair. Thus distinct paths
   share no parent. Their closed geometric supports can still touch on
   original edges and vertices.
4. [RouteLinks](RouteLinks.lean) and [RouteConnected](RouteConnected.lean)
   identify the active connected components. [SelectedFaces](SelectedFaces.lean)
   proves that each occupied tetrahedron uses exactly two different facets.
   Each pyramid uses exactly its chosen lateral facet. A new internal
   interface joins the two children of every matched pair at a split.
5. [ParentCount](ParentCount.lean) charges two incidences to a tetrahedron
   whose parent edge is kept and two further incidences to every split.
   The directed incidences number at most twice the retained edge count.
   If D tetrahedra are split then 2D ≤ F. The exact additional cost is 3D,
   giving at most 8T + F + 3D ≤ 13T parent cells, using F ≤ 2T.

### Marked openings on the actual interfaces

[FacetTransport](FacetTransport.lean) constructs a bijection of the
extreme points of two tetrahedral facets. It fixes common points and
exchanges the two omitted vertices. [TransportEndpoints](TransportEndpoints.lean)
and [ForestMarks](ForestMarks.lean) choose compatible marks simultaneously
on the paths. [TransportSplit](TransportSplit.lean) and [PortMarks](PortMarks.lean)
prove that a matched pair lifts through the new inner triangle in one way.
[RouteMarks](RouteMarks.lean) shows that each pyramid mark is a corner of
its chosen base edge.

[PassageOrder](PassageOrder.lean), [PassagePorts](PassagePorts.lean) and
[PassageCharts](PassageCharts.lean) put the two marked facets of a
traversed tetrahedron in reference order 012 and 013, or 201 and 301.
[PyramidSymmetry](PyramidSymmetry.lean) and [PyramidChart](PyramidChart.lean)
reorder the base so that the selected triangle has order 014, keeping its
fitted denominators. The frame maps apply to whole parent bodies and their
selected faces. The same charts transport the passage solids below.

[Aperture](Aperture.lean) proves the formula for four interior points
and the reversal rule. [ApertureCover](ApertureCover.lean) proves coverage
by coning and splitting triangles. [ApertureFaces](ApertureFaces.lean)
checks integer separating lines in barycentric coordinates for every
pair of different pieces. [OpeningFaces](OpeningFaces.lean) transports
these contacts to the physical triangle. [OpeningMatch](OpeningMatch.lean)
allows either numbering of the two unmarked corners. [RouteOpenings](RouteOpenings.lean)
and [OpeningTraces](OpeningTraces.lean) apply these facts to ordinary
crossings and the new interfaces in a center split. The common closed cap
and the set of seven triangles agree on the two sides. This is a partition
of one triangular interface. A global common refinement of all subsequent
three-dimensional cells still has to be constructed.

### Certified passage solids

[HexSupport](HexSupport.lean) specifies six supporting planes by equalities
at the four designated corners of each face and strict inequalities at the
other four. [HexBasis](HexBasis.lean) recovers a basis and nonempty interior.
[HexExpose](HexExpose.lean), [HexTangent](HexTangent.lean) and
[HexLattice](HexLattice.lean) prove extremality, the cube graph and
completeness of the six facets. [HexDiagonal](HexDiagonal.lean) supplies
the open diagonal intersections. [HexCertificate](HexCertificate.lean)
combines them into a [SolidHex](SolidHex.lean). This is a sufficient
criterion for the input cells used here.

[TetPlanes](TetPlanes.lean) and [TurnPlanes](TurnPlanes.lean) verify all ten
reference cells with integer arithmetic connected to the coordinate formulas.
[TetAssembly](TetAssembly.lean) and [TurnAssembly](TurnAssembly.lean) map
them to the actual parents. [PlacedChannels](PlacedChannels.lean) constructs
all batches simultaneously. A traversed tetrahedral piece has one cell, a
pyramid has four, and an unused piece has none. The two possible turns can
be chosen independently for these geometric statements. The subsequent
phase and coloring rules may constrain which of these choices to use.

[WindowIsolation](WindowIsolation.lean) proves that every point of a closed
aperture belongs to exactly two parents. [BatchContacts](BatchContacts.lean)
shows that a nonempty cross-parent intersection of frusta is a shared
aperture or the intersection of two original bases. In particular nonconsecutive
cells of a single path may meet along an original edge. The
[global channel mesh](ChannelMesh.lean) is regular and its full-facet
components agree with the [retained paths](ChannelLinks.lean).
Here `exact_skin` concerns the original frontier of K. Other facets of
the partial mesh can border the unfilled volume.

### What has been proved about the remainder

Fix one parent P. Write U for its closed channel support and R for the
closure of the interior of P minus U. [Residue](Residue.lean) proves
compactness, P = R ∪ U and int R = int P ∖ U. [SharedCap](SharedCap.lean)
and [TerminalCap](TerminalCap.lean) handle neighborhoods of the relative
interiors of shared and terminal quadrangles. [HexFrontier](HexFrontier.lean)
and [LateralRest](LateralRest.lean) address seams and whole side faces.

[ResidualBoundary](ResidualBoundary.lean) establishes the following identities
for the actual placements. For a traversed parent let A denote the boundary
of P with the relative interiors of its two terminal caps removed. Let B be
the union of all lateral faces, with Bᵢ the four sides of frustum Hᵢ.

- R ∩ ∂P = A and ∂R = A ∪ B.
- R ∩ U = B and R ∩ Hᵢ = Bᵢ for every i.
- For a selected crossing, [ResidualInterfaces](ResidualInterfaces.lean)
  identifies the common remainder with exactly the seven closed triangles.
  An unselected contact, even of lower dimension, stays intact.

### A direct construction of the closed remainder

The proof of [`reference_tets`](ReferenceProof.lean) uses the four fixed
reference geometries. It bypasses the manifold argument of Section 5.2.
It does not assert the separate PL manifold statement about the remainder.

| Table | Retained tetrahedra | Temporary cones | Pairs checked | Exterior triangles | Lateral triangles |
| --- | ---: | ---: | ---: | ---: | ---: |
| T0 | 25 | 20 | 990 | 16 | 16 |
| T1 | 26 | 20 | 1,035 | 16 | 16 |
| P0 | 102 | 80 | 16,471 | 10 | 64 |
| P1 | 81 | 80 | 12,880 | 10 | 64 |
| Total | 234 | 200 | 31,376 | 52 | 160 |

[TileSplit](TileSplit.lean) certifies closed contacts using a plane per
pair. Every vertex outside the shared set is strictly separated.
[TileWitness](TileWitness.lean) checks positive orientation, convex
combinations in the parent, and a supporting plane or a neighbor for
every triangular facet. [TetSeal](TetSeal.lean) rules out gaps in a
convex parent by finding a hypothetical boundary point away from the
edges. The same test certifies the separate cone covers of the frusta.
[TileTrim](TileTrim.lean) then removes those temporary tetrahedra.
The retained union equals the closure of the parent interior minus the
closed channel support, with the difference taken before closure.

[TileBoundary](TileBoundary.lean) and [TileResult](TileResult.lean)
prove both inclusions of the boundary equality. Every listed triangle
is a whole facet of a retained tetrahedron. [TileRings](TileRings.lean)
identifies the exterior triangles, including the shifted exit of P1.
[TileSides](TileSides.lean) identifies the 16 triangles on each frustum
using the column weight 12 in the first pyramid step and 1 elsewhere.
[TilePreserved](TilePreserved.lean) excludes the removed aperture
centers and base centers, so each coarse face contained entirely in the
remainder lies in a single retained cell as a face.

[MappedRest](MappedRest.lean), [MappedSkin](MappedSkin.lean) and
[PreserveFaces](PreserveFaces.lean) transfer the covers, boundaries
and surviving faces under positive projective changes of coordinates.
[TraceAlign](TraceAlign.lean) chooses the matching local covers for
the actual openings. [UnitedRest](UnitedRest.lean) proves both directions
of face contact between all retained cells. At selected crossings the
seven triangles are shared facets. Elsewhere the intact intersection
of the parent bodies is a common face, including the edge and point cases.

[GlobalAlong](GlobalAlong.lean) shows that the global remainder
meets each frustum exactly along its lateral faces. Each tetrahedron
meets that frustum in an extreme subset of the tetrahedron. That
intersection can occupy just a triangle of a quadrilateral facet.
Thus the final gluing requirement for the refined hexahedra is essential.

[RestBudget](RestBudget.lean) gives at most 26 tetrahedra per tetrahedral
parent and 102 per pyramid. At most 13T parents and F ≤ 2T pyramids
give the bound 26·13T + 76·2T = 490T. [MixedRegions](MixedRegions.lean)
proves coverage and disjoint interiors, with at most 509T convex pieces
after adding the channels. [RemainderMesh](RemainderMesh.lean) supplies
these results from the two input conditions, including the initial
tetrahedralization when none is supplied. Rationality at this stage
is stated for the initial tetrahedralization.

### Finishing the channels

[ColoredChannels](ColoredChannels.lean) constructs a simultaneous choice of
turns, frusta and a vertex correction for the singular marking.
[MirrorBandRest](MirrorBandRest.lean) supplies a local tetrahedralization
for each realized parent. Its data record a whole tetrahedral facet for
every side triangle. [MirrorBandLateral](MirrorBandLateral.lean) proves
that these closed triangles cover the lateral surface, including its seams.

[PanelSeal](PanelSeal.lean) and [MirrorBandFill](MirrorBandFill.lean)
construct the reflection filling with 332 cells per frustum and whole caps.
[SharedWeights](SharedWeights.lean) assigns one weight table in physical
coordinates. A lateral zero edge contains a cut point private to its
frustum. This proves uniqueness of the frustum prescribing the weight.
All other edges can use the default positive value. There is no need for
the projective charts of different parents to agree on midpoint images.

### Refining the tetrahedral cover

[WeightedTriangle](WeightedTriangle.lean), [WeightedHalfFit](WeightedHalfFit.lean)
and [ExchangeFill](ExchangeFill.lean) implement local face and tetrahedron
rules. [MirrorTetFill](MirrorTetFill.lean) supplies the reflected building
block of 86 cells. [TetAgreement](TetAgreement.lean) proves conformity
using each actual tetrahedral intersection, including lower-dimensional
contacts. [ResidueFill](ResidueFill.lean) proves that a cover by m
tetrahedra produces a filling with at most 774m cells, recording the faces
induced on each mixed triangle and rationality under rational data.

### Assembly and count

[FilledChannels](FilledChannels.lean) proves coverage of the complete
interface by common closed facets of the two refined meshes. This is
where a side triangle carrying the same weighted subdivision on both
sides is used. The intermediate tetrahedron and the unrefined frustum
can have a partial-facet intersection. [ChannelComplete](ChannelComplete.lean)
joins the refined complexes, extracts the exact outer boundary and
constructs the indexed `Output`.

[FittedChannels](FittedChannels.lean) transports the ordered local
triangles to the combined cover and applies `closed_output`. For every
compatible comparison triangulation with T tetrahedra there are at most
19T frusta and at most 490T residual tetrahedra. Therefore

```text
H ≤ 332 (19 T) + 774 (490 T) = 385568 T.
```

This estimate concerns the actual output cells. It is an existence upper
bound and gives no optimality, aspect ratio or runtime guarantee.
[PrescribedBoundary](PrescribedBoundary.lean) closes the original target.

### Rationality for the same bound

The main statement quantifies the rational and size conclusions separately.
The stronger [joint result](SimultaneousBoundary.lean) also deals with
arbitrary real comparison tetrahedra for rational boundary data.

[CompatibleHat](CompatibleHat.lean) interpolates the nodal function for one
interior vertex. It vanishes on the boundary and outside the solid. For a
small displacement D, the map sends x to x + h(x)D. [MovingLines](MovingLines.lean)
and [HatLines](HatLines.lean) prove unique solvability on each line parallel
to D by strict increase and the intermediate value theorem. The finitely
many positive slope inequalities hold in an open neighborhood of the
current vertex, so a rational new point is available. [RationalSlide](RationalSlide.lean)
proves the map is an ambient homeomorphism and an affine isomorphism on
each tetrahedron. [CompatibleTransport](CompatibleTransport.lean) preserves
the diagonal assignment and the exact number of tetrahedra.
[RationalMoves](RationalMoves.lean) iterates over the finite vertex slots.
Finally [BoundaryJoint](BoundaryJoint.lean) chooses the minimum cardinality
among all compatible triangulations to obtain one common bound.

## Scope of the evidence

The proof is classical and existential. The example meshes in the paper,
their numerical quality, the Jacobian appendix and the historical question
of novelty are separate matters. Kernel checking establishes the indicated
formal types relative to the Lean foundations and imported libraries.
Review of the translation of the manuscript into those types remains a
mathematical responsibility.

See the [reproduction instructions](README.md) and [saved audit](audit-report.json).
