# From a relative triangulation to one star-shaped region per tetrahedron

[Relay.md](Relay.md) retains this construction through the local boundary count and replaces the final star filling. The current code builds on Relay with [axial fillings](Axis.md) and the [unit-weight comparison](Pure.md). The estimates below record the original proof for comparison.

**Status.** A mathematical argument for review. [PrismCounts.lean](PrismCounts.lean) checks the arithmetic from the local profiles and the two schedule totals. The geometry and the interface construction below are outside that file.

## Claim

Let $K$ be a compact connected polyhedral three-manifold embedded in $\mathbb R^3$. Its prescribed boundary is an embedded face-to-face quadrangulation with $F$ strictly convex planar faces, possibly on several components. Assume $F$ is even and every mod-two boundary edge cycle bounding a two-chain in $K$ has even size. Interior vertices are allowed. For any straight triangulation with $T$ nondegenerate tetrahedra inducing exactly one diagonal per prescribed face, the proposed construction gives

$$
  H\ \le\ 1059(54T-5F)=57\,186T-5\,295F.
$$

This uses the [local prism construction](Prism.md). No common kernel for $K$ is required. For rational boundary vertices the mesh can be rational, including when the comparison tetrahedra initially have real coordinates. Taking the minimum over the possible comparison triangulations gives the same expression with $T_*$. This does not estimate $T_*$ from $F$.

### Preliminary results used

A compatible triangulation exists by the [relative tetrahedralization argument](https://github.com/lililii124/PolyHex-/blob/v1.2.0/paper/routing.tex). One first refines the boundary in a finite plane arrangement, recording even coplanar edges. Each extra surface vertex is removed from its planar fan or its two fans at a seam. Retriangulate these fans without that vertex and cone the new closed star boundary from a small inward displacement. The opposite link triangles see the original vertex strictly and retain that sign under small displacements. Each step removes a boundary vertex. The exact implementation [relative_tet](relative_tet/solver.py) also offers adaptive plane cuts before recovery. [auto.py](auto.py) can start at the quadrilaterals, with no tetrahedra supplied.

If a smaller comparison triangulation uses irrational interior points, perturb them by small rational displacements while fixing the boundary. The displacement field, affine on each tetrahedron and zero outside the solid, has global Lipschitz constant below one for sufficiently small perturbations. Subdividing any straight line at the finitely many simplex crossings proves the global estimate. Identity plus displacement is a homeomorphism by contraction for its inverse equation. It fixes the exterior, so the number of tetrahedra and boundary are unchanged.

Assign a mod-two value $p$ to each edge. Prescribe one on original boundary edges and zero on diagonals. Require the sum on every triangular face to be zero. Inconsistency would give a mod-two sum of triangles with all unknown edges canceled and prescribed sum one. Adding a boundary half-face for each remaining diagonal removes the diagonals and preserves the prescribed sum, contradicting the cycle hypothesis. On each original tetrahedron the values are differences of labels of the four vertices, unique up to reversal. Only differences are shared. The triangular annulus example has an odd longitudinal circuit and admits these differences without a global vertex coloring.

## 1. Displace diagonal midpoints

Mark the $F$ selected boundary diagonals. Split the tetrahedra around each marked edge at its midpoint, in a fixed global order. At first leave all midpoints in place. A descendant retains at most three original vertices after its first split, so there are at most eight leaves per original tetrahedron. On a triangular face with $d_f$ marked edges there are exactly $1+d_f$ subtriangles. After each cut every other original edge belongs to only one child of that triangle.

Displace each midpoint a small distance towards the inward side of its original quadrilateral. Add the convex pyramid over that quadrilateral with apex the displaced point. The two original half-faces are now replaced on the family side by the four lateral triangles. The two half-faces of an original quadrilateral necessarily belong to different tetrahedra, since four corners of that quadrilateral are coplanar.

For a precise geometric check, temporarily split each added pyramid along its original diagonal. At zero displacement all ordinary descendants have strictly positive oriented determinants. They remain positive at sufficiently small displacement. The two added tetrahedra per pyramid have the correct positive signs for any strictly inward displacement. All internal oriented triangular faces cancel, including faces incident to different marked edges. The uncanceled boundary is exactly the original triangular boundary. The [oriented coverage argument](Prism.md) gives the embedded subdivision. Equivalently the displacements can be made successively by the closed-star argument above. No new base diagonal belongs to the final mesh.

## 2. Absorb every pyramid

Call the descendants of an original tetrahedron its family. Assign each pyramid to either of the two families incident to its original half-faces. Add it to that family alone. It meets its owner along the two lateral triangles over the two sides of that half-face other than the diagonal. These triangles form a disk. There is no extra contact with the fourth base corner, which cannot lie in the original tetrahedron. Combinatorially the only common vertices are the three original corners and the new apex. Two pyramids assigned to the same family have bases sharing the original edge at the intersection of the corresponding original triangles. Their mutual contact is already in the attaching disks. The family remains a ball after each attachment.

The following kernel argument is the essential step. An original tetrahedron has at most three boundary triangles, since four such triangles would isolate it in the connected face graph and could not realize paired coplanar half-faces. Let $k$ be the number assigned to it. Choose an anchor $a$ as follows.

| $k$ | Anchor |
|---|---|
| 0 | Original tetrahedron centroid |
| 1 | Centroid of the owned half-face |
| 2 | Midpoint of the common edge of the two owned half-faces |
| 3 | Common vertex of the three owned half-faces |

At zero displacement $a$ lies strictly inward of every original face other than the owned half-faces, hence of all their oriented subtriangles. There are finitely many such tests. They persist for small positive displacement.

Each newly exposed lateral triangle of an absorbed pyramid has base an edge of the **other** half-face. In the plane of the quadrilateral, strict visibility of that lateral triangle from $a$ is exactly strict inwardness relative to this edge. For $k=1$ the anchor is interior to the quadrilateral. For $k=2$ the shared edge belongs to both original quadrilateral rims. It cannot be a diagonal because a diagonal occurs only in the two coplanar halves of its own quadrilateral. The midpoint is off both other edge lines. For $k=3$ the three marked diagonals are different. Each boundary triangle has just one marked edge, so no edge common to two of these triangles is marked. The common vertex is opposite the marked diagonal in each assigned half-face. It therefore lies strictly inward of both newly exposed edge lines. Strict convexity is used here.

The anchor lies on the assigned bases. Move it a sufficiently small positive fraction towards the original tetrahedron centroid. This makes every base inequality strict and preserves all the other strict tests. The resulting kernel gives a conforming cone decomposition even if the family is nonconvex. The program halves a common displacement until the determinant and anchor tests pass, then uses linearity to compute a safe inward step. All tests are rational.

## 3. Choose consistent triangular traces

A displaced vertex inherits the local label of either endpoint of its marked diagonal. Both endpoints have the same label. This rule is consistent on shared triangles up to reversal and agrees with both halves of each pyramid. Every subtriangle of an original monochromatic triangle is monochromatic. Every subtriangle of a mixed triangle is mixed, since only the equal-label edge can be marked. Replacing an owned half-face exchanges its two mixed subtriangles for two mixed subtriangles of the other half-face.

Bisect every zero edge of a triangular interface in **physical** coordinates. A mixed triangle now has one midpoint and a monochromatic triangle has three. The [exact affine templates](tiles.py) give the following choices.

| Triangle | Odd trace | Even trace | Difference |
|---|---:|---:|---:|
| One bisected edge | 5 | 6 | 1 |
| Three bisected edges | 3 | 6 | 3 |

For the three-midpoint case with vertices $v_i$, midpoints $m_i$ of $v_iv_{i+1}$ and centroid $g$, take the three corners $(v_i,m_i,g,m_{i-1})$. The even version replaces the corner occurrence of $g$ by $z_i=(2g+m_i+m_{i-1})/4$ and adds $(m_i,z_{i+1},g,z_i)$. For the one-midpoint case the exact six-tile connectivity and coordinates are in the first four construction functions of [tiles.py](tiles.py). The even template rotates the four rim entries by one place **before** applying the six-tile connectivity. Without that rotation it would have a flat corner. All four lists are verified on $(0,0),(1,0),(0,1)$ by oriented areas, strict turns, segment contacts, and the exact outer loop. Affine invariance supplies every triangle. Use one canonical order per geometric interface, including the non-symmetric template. Original boundary edges carry value one and are never bisected.

## 4. Repair parity on a four-regular multigraph

Put one graph vertex per original tetrahedron. Each original interior triangle contributes one edge. The two half-faces of a boundary quadrilateral give one additional edge joining their two incident families. This graph is connected via the original interior triangles alone. Every vertex has degree four. Parallel edges are allowed. Each graph edge now represents one interface subdivided into triangles. In the absorbed case the interface consists of the two lateral triangles over the unowned half.

Select one distinguished subtriangle per graph edge. Start with odd traces on every triangle. A family originally having $d$ marked edges sees $4+2d$ triangular pieces after absorption. This even number follows by summing $1+d_f$ over its four original faces. Its starting parity is thus its number of assigned bases modulo two. The sum of required parities is $F$ modulo two. A tree sweep from the leaves solves the parity equations. At each leaf switch its parent edge when needed, flipping only its distinguished subtriangle on both sides. The root is correct by even total parity. The complementary edge set gives a second solution because every graph vertex has even degree.

At this stage every local boundary is an even quadrangulated sphere with a strict kernel point. Adjacent families may touch across several closed pieces. On each shared interface the two traces are identical, and along any shared edge the midpoint convention is single-valued. Complete the families independently by the prism construction, retaining each entire local boundary. Their intersections are common subcomplexes. An intersection of two final convex cells that is a union of faces on each side is a single common face when nonempty. Indeed a relative interior point of the intersection belongs to a minimal face on either side, and extending the segment from any other point a little beyond the relative interior point shows the whole intersection lies in that face. This also handles isolated vertex or edge contacts.

## 5. Count both schedules

For one family let $q$ count its original boundary triangles, $d$ its marked edges. The table omits the assigned bases, which sum to $F$ in either schedule.

| Local labels | Restrictions | All-odd count | Sum of increases over both schedules | Average at most |
|---|---|---:|---:|---:|
| $4+0$ | $q=0,\ d\le6$ | $3(4+2d)$ | $12$ | 54 |
| $3+1$ | $q\le d\le3$ | $3(1+d)+5(3+d)$ | $6$ | 45 |
| $2+2$ | $q\le d\le2$ | $5(4+2d)$ | $4$ | 42 |

In the middle row the three equal vertices span the only monochromatic triangle and every marked edge lies in it. Each distinguished subtriangle changes exactly once across the two schedules. Distinct original boundary triangles in one tetrahedron have distinct marked diagonals. Each average is therefore at most $54-3q$. The local count in either schedule, including assigned bases, never exceeds 60. Choosing the cheaper **global** schedule and using $\sum q=2F$ gives at most $54T-5F$ quadrilateral incidences over all local boundaries. Applying the local factor 1059 proves the stated bound. No claim of optimality, coordinate conditioning or linear execution time is implied.
