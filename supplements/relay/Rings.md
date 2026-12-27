# An optimal six-cell transition for an inset quadrilateral

[Six.md](Six.md) gives a broader criterion. The implementation retains both quick constructions below and then applies the additional test to the same incident hexahedron.

Take a strictly convex planar quadrilateral facet $C=C_0C_1C_2C_3$ of a convex cube-type hexahedron $H$. Replace that face by an interior strictly convex quadrilateral $K$ and the four strictly convex coplanar panels $C_iC_{i+1}K_{i+1}K_i$ in cyclic order. The other five facets must stay whole. The construction is local to one hexahedron, including when it belongs to a much larger mesh.

**Claim.** At least six cells are necessary. Six suffice under either of the geometric tests below. Hence the increment of five cells is optimal when making this one local replacement. Global optimality for a sequence of replacements is a separate question.

## Lower bound

Write $B$ for the opposite facet and $S_i$ for the four sides. A convex cell can own at most one of the five coplanar top tiles since the supporting plane cuts it in a single face. Therefore five cells are necessary. Suppose exactly five suffice.

The five intact facets $B,S_0,\ldots,S_3$ have distinct owners. At a bottom vertex, a cell owning two incident facets contains two edges of the third, and consequently owns that whole facet. This uses conformity and convexity, since the convex hull of those edges meets the relative interior of the third facet. Propagating around the bottom forces one cell to contain all eight original corners, which would fill $H$ and leave no place for the prescribed top subdivision. Two opposite side facets in a single cell would also contain all eight corners.

Each cell must now own exactly one top tile. A side owner contains the two endpoints of its top rim edge, so its tile must be the corresponding panel. Indeed every point of that cell on the top plane belongs to the owned tile. The bottom owner must then own $K$. The bottom owner and the owner of $S_i$ share the bottom edge of $S_i$ and also the edge $K_iK_{i+1}$. Their common face must be a quadrilateral, containing both edges. In the side owner this third facet meets the side along its bottom edge and the panel along the inner edge. But the side and the panel meet along the outer rim edge. The third facet and the panel meet the side along **opposite** edges and must therefore be opposite facets of a combinatorial cube. They cannot share the inner edge. This excludes five cells even with real interior coordinates.

## A projective contraction for concurrent connectors

Find a point $P$ strictly inside $C$ and a positive affine functional $\ell$ on its plane such that

$$
 K_i=\frac{C_i+\ell(C_i)P}{1+\ell(C_i)}.
$$

For each connector $C_iK_i$ the test recovers the positive ratio along the line to their common point. Fit the first three values by an affine function and check the fourth. A constant function gives any ordinary homothetic inset. Extend $\ell$ affinely in space, adding a sufficiently large multiple of the inward face equation of $C$ so that all eight vertices have positive values. Define $J(v)=(v+\ell(v)P)/(1+\ell(v))$. On homogeneous coordinates its matrix is $I+\widehat P\ell$, with determinant $1+\ell(P)>0$. The denominator is positive throughout the convex cell. The map fixes $P$, preserves each ray through $P$, and moves every other point strictly towards $P$.

The five cones from $P$ over the other facets cover $H$ with disjoint interiors. The image of each is the cone from $P$ to its corresponding image facet. On each cone the region between the two bases is a convex hexahedral frustum, since both planes cross every generating ray in the same strict order. Adjacent frusta share the full panels over common edges. Their remaining inner boundary is filled by the single hexahedron $J(H)$. The resulting six cells preserve all five other facets and induce precisely the five requested tiles.

## Nonconcurrent connectors in a parallel chart

Two support forms $L_C,L_B$ vanish on the corresponding opposite caps and are nonnegative on $H$. Their sum is strictly positive. Divide homogeneous representatives by $L_C+L_B$, making the two caps parallel planes at levels 0 and 1 of $L_C$. Use stars to denote these representatives. Let $B_i$ be the bottom vertex joined to $C_i$ by the original rail.

Assume every oriented edge of $K^*$ is a positive multiple of the corresponding edge of $C^*$. The analogous relation for $B^*$ holds automatically because each side is planar. This test permits distinct offsets on different sides of a rectangle. The four connectors need not be concurrent. Choose small $t>0$ and put

$$
 V_i^*=K_i^*+t(B_i^*-C_i^*).
$$

The four $V_i^*$ have level $t$. Each edge difference is a positive multiple of the corresponding cap edge difference for sufficiently small $t$. Use the hexahedra between $B,V$ and between $V,K$. Parallel oriented corresponding edges imply that each intermediate section is the convex interpolation of its two end polygons with the same edge directions. This follows by adding corresponding supporting values in the common normal fan. Thus the hull of each pair of caps has the two caps and the four intended planar side quadrilaterals.

For each $i$, the other cell runs between sections $B_i C_i K_i V_i$ and $B_{i+1} C_{i+1} K_{i+1} V_{i+1}$. Each is a strictly convex trapezoid, with $K_i V_i$ parallel to $C_i B_i$ in the chosen chart. The four connecting segments are parallel in a common positive direction, transverse to both section planes. To see transversality, the section plane meets the cap plane along $C_iK_i$, which is off the rim edge by strict convexity of the panel. Projection along the common direction identifies the two trapezoids, and the separation of the planes is positive at all four corners. The intervening region is a convex cube-type hexahedron. This also shows that the orientation on the far side of each panel is the one inherited from the outer side.

Equivalently, for $0\le z\le t$ the inner section has corners $K_i^*+z(B_i^*-C_i^*)$. For $t\le z\le1$ it interpolates between $V_i^*$ and $B_i^*$. In the lower range the enclosing rim is $C_i^*+z(B_i^*-C_i^*)$, so the quadrilateral annular panels retain strict convexity for all sufficiently small $t$ by continuity. Above $t$, shrinking the inset displacement by the common positive factor $(1-z)/(1-t)$ retains the side ordering. More explicitly, the connector directions are fixed and the corresponding inner and outer edges remain positively parallel, so each panel keeps its four strict turn signs until the panels collapse at $z=1$. This proves the section-by-section partition. All new vertices lie in the positive chart for sufficiently small $t$. Mapping back preserves incidences and strict convexity. The implementation tests at most 32 successive dyadic values of $t$ and accepts only a verified result.

## Recognition and checks

The [recognizer](rings.py) detects a center with degree-three corners, walks across its four edges, checks a common outer rim and the absence of other nonfacial contacts, and records the reverse operations. Candidate reductions are accepted in the direct path only after reconstructing and checking the complete prescribed shell. A failed recognition or failed lift can be bypassed by the general construction. No relaxation of prescribed boundaries is made in the final result.

The [single](ring-single.json) and [nonconcurrent](ring-offset.json) examples have the same skew solid of volume $256/495$. Both have ten final boundary quadrilaterals and use exactly six cells. These are distinct from the nonplanar-waist bicuboid with the same face count. The [viewer](Demo.html) replays all intermediate meshes. A successful sequence of $r$ replacements adds $4r$ prescribed faces and $5r$ cells and leaves the external interfaces of every replaced owner intact.
