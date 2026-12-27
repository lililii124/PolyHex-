# A tetrahedral transition with four independent triangle weights

**Claim for review.** Split opposite edges $IJ$ and $UV$ of a nondegenerate tetrahedron once each. Prescribe on the four triangular facets the five-quad mixed patch, with positive edge weights $w_I,w_J$ and $w_U,w_V$ governing the two split points. On $IJU,IJV,UVI,UVJ$ prescribe arbitrary independent positive singleton weights $h_U,h_V,h_I,h_J$. The construction below realizes these traces by 118 convex hexahedra with planar facets. Each opposite pair of five-quad patches can be replaced by two ten-quad patches, at a cost of 20 extra cells per pair. All coordinates can be rational for rational data.

## A separating disk

Use reference vertices $I=(1,0,0)$, $J=(-1,0,0)$, $U=(0,1,1)$ and $V=(0,-1,1)$. The reference tetrahedron has $|y|\le z\le 1-|x|$. Put

$$
8(K,O,L,M,W,Z)=((5,0,2),(0,0,7),(0,2,6),(0,5,6),(2,2,4),(2,3,4)).
$$

In the first quadrant take the four quadrilaterals

$$
 KOLW,\quad MUIZ,\quad IKWZ,\quad LMZW.
$$

Their projected cycles have the same strict turn sign and cancel on all interior edges. Their combined outline is the triangle in $x,y\ge0,\ x+y\le1$ with two extra vertices on the $y$-axis and one on the $x$-axis. Triangulating each quadrilateral by either diagonal and using signed crossing counts proves exact tiling. Equivalently, their projected interiors are disjoint by inspection of these four cycles. The graph heights agree along shared edges. The four planes, in order, have equations $a x+b y+z=t$ with the following coefficients.

| $a$ | $b$ | $t$ | Smallest magnitude of a projected corner determinant |
|---|---|---|---|
| 1 | 1/2 | 7/8 | 1/16 |
| 1/3 | -2/3 | 1/3 | 3/32 |
| 2/3 | 0 | 2/3 | 3/64 |
| 1 | 0 | 3/4 | 1/32 |

Reflect in $x=0$ and $y=0$ to complete a graph disk with 16 quadrilaterals whose outer rim is $IUJV$. Each interior vertex is strictly inside the tetrahedron, so the two regions separated by the disk meet only along it. The region below the graph is invariant under the exchange of $U,V$ and the region above it under the exchange of $I,J$.

## Supports for the two reflection fillings

Use a pole $p=(0,1/128,1/8)$ on the positive-$y$ half of the first region, and a pole $p=(1/128,0,15/16)$ on the positive-$x$ half of the second. In each case $m$ is the reflected pole. The mirror sections have strictly interior centers $(p+m)/2$. Their outlines follow the two edges of the external triangles on the mirror, split once in total on the original common edge, and the polygonal profile of the separating disk. The first profile uses four segments and the second six. The mirror outlines thus have six and eight edges, respectively.

For the lower region the four inequalities
$$
 t-1/8-3|b|/128>0
$$
give strict inwardness of both $p$ and $2m-p$ at every non-base plane of the separating disk. For the upper region use
$$
 15/16-t-3|a|/128>0.
$$
The minima over the four planes are $37/192$ and $5/128$. The remaining external supporting planes are $z=y$ and $z=1-x$ respectively. Both tests there are immediate. At height zero these inequalities also prove strict visibility of every mirror rim edge from the corresponding center.

### Convexity and cancellation of the cells

The individual halves can be nonconvex. Use the boundary of each positive half, omitting its mirror base, as an oriented skin. The following proof uses its facet planes and incidence data only. Write $s$ for signed transverse height, $n$ for the positive unit normal, $c=(p+m)/2$, and $p=c+\eta n$, with $\eta>0$. For every vertex $v$ of the skin put

$$
q(v)=(v+p)/2,\qquad
r(v)=m+\frac{\eta}{s(q(v))+\eta}(q(v)-m).
$$

Each skin quadrilateral $G$ contributes the two frusta $G\to q(G)$ and $q(G)\to r(G)$, together with their reflections. The first is a truncation of the pyramid with apex $p$, strictly inward at $G$. The second truncates the pyramid on $q(G)$ with apex $m$. Its apex is strictly inward at $q(G)$ by the $2m-p$ test. The mirror separates its apex strictly from all of $q(G)$ since $s(q(v))\ge\eta/2$. Both cuts meet every lateral edge strictly between its endpoints. This proves strict convexity of the six quadrilateral facets and the cube incidence pattern in each frustum. The outer cap inherits the skin orientation. The two frusta induce opposite orientations on the common cap. Along every shared skin edge, the two induced orders of its endpoints are reversed, so the two copies of each swept side cancel. Reflection cancels the caps on the mirror.

For an oriented rim edge $[v,w]$, use coordinates
$$
c+\alpha(v-c)+\beta(w-c)+sn,\qquad t'=\alpha+\beta.
$$
Strict inwardness of $c$ at the edge makes this an affine coordinate system. A belt cell is given by $\alpha,\beta\ge0$ and $(t',s)$ in the convex quadrilateral

$$
 (1,0),\quad (1/2,\eta/2),\quad (1/3,0),\quad (1/2,-\eta/2).
$$

Indeed the endpoint profiles are $v,q(v),r(v),\overline{q(v)}$ and the corresponding four points at $w$, where the bar denotes reflection. The radial coordinate $t'$ is strictly positive on the profile, so lifting each profile vertex to the two ends of the interval $0\le\alpha\le t'$ gives exactly eight distinct vertices and six strict quadrilateral facets. Neighboring belt cells share the whole endpoint profile with opposite orientations. To see this, in the mirror plane the two edges incident to a rim vertex have their other endpoints on opposite sides of the radial line through that vertex, by strict inwardness of the center at both oriented edges.

The belt sides cancel the swept rim sides with the correct signs. To check this locally, write the incident skin plane as $t'=1-as$, with inward side $t'<1-as$. The tests for $p$ and $2m-p$ give $-1/(3\eta)<a<1/\eta$. Thus the positive-height vertices of $G$ satisfy $t'>1-s/\eta$, while the belt lies in $t'\le1-s/\eta$. The vertices of $q(G)$ off the swept rim edge have $s>\eta/2$ and
$$
 t'=1/2-a(s-\eta/2)<(1+s/\eta)/3,
$$
while the belt satisfies the reverse weak inequality. This handles the second frustum. Reflection gives both lower signs.

### Coverage and all closed intersections

The separating disk cancels between the two regions. The remaining oriented boundary is exactly the prescribed surface of the reference tetrahedron. For any point off the finitely many facet planes, a generic ray to infinity counts membership in each closed convex cell by signed facet crossings. Summing gives the indicator of the tetrahedron, because each internal facet is paired with its opposite. Hence no two interiors meet and no cell extends outside the tetrahedron. The finite union is closed and covers the tetrahedron by density.

For two cells $C,D$ with nonempty intersection, take $x$ in the relative interior of $C\cap D$. Choose a ball about $x$ missing every closed cell and every face that does not contain $x$. The ball intersected with the interior of the tetrahedron is convex. Join points of $\operatorname{int}C$ and $\operatorname{int}D$ in this set by a generic polygonal path avoiding all edges and vertices. Every crossing passes through the relative interior of a paired facet. The two adjacent cells there occupy opposite half-neighborhoods, leaving no room for a third full-dimensional cell. The facet contains $x$ by the choice of ball. Consequently the minimal faces of the two cells containing $x$ are both the minimal face of this facet containing $x$. Induction along the path gives the same face $F$ of $C$ and $D$. Conversely, every point of $C\cap D$ belongs to $F$, since a segment in the intersection from that point through the relative interior point $x$ extends past $x$. Thus $C\cap D=F$. This also rules out unintended partial contacts on the boundary.

With short traces each upper skin has $8+5=13$ quadrilaterals. The two fills have $4(13)+6=58$ and $4(13)+8=60$ cells. Changing one pair of exterior traces to ten quadrilaterals each adds five upper faces and leaves the rim unchanged.

### Size within this class of interfaces

The sixteen separating quads are minimal for a graph disk with unsplit outer edges whose coordinate axes run along mesh edges and whose quadrilaterals have strictly convex projections. Indeed one projected quadrant is a triangle with $m$ boundary vertices, including $m-3$ straight-angle subdivisions on its two coordinate sides. Let $k$ count interior vertices and $f$ quadrilaterals. Euler's formula and edge incidence give even $m\ge4$, $f=k+m/2-1$ and $2f-m/2$ interior edges. Every straight-angle vertex needs an interior edge, and every interior vertex has degree at least three.

If $f\le3$, then $m\le8$. For $m=8$, at most two interior edges cannot reach all five straight-angle vertices. For $m=6$, at most one interior vertex is possible. With none, the one interior edge cannot reach all three straight-angle vertices. With one, all three interior edges must join it to these three vertices. Two are consecutive on the same side, forcing a triangle. For $m=4$, at most two interior vertices are possible. With none the quadrilateral is degenerate. One would need degree at least three with just two interior edges. Two would need six incidences from four interior edges, of which at most one joins the two interior vertices. This exhausts the cases. With $f=4$ the same argument excludes $m=4$ because three interior vertices would need nine incidences from six edges, forcing an interior three-cycle, impossible in a quadrangulated disk. For $f\ge5$ the disk already has at least 20 quadrilaterals by symmetry. The two fills then cost at least $4(20+10)=120$ before the belts. For $f=4$ we have shown that $m\ge6$ per quadrant. Under the stated reflections, the two whole mirror profiles together have $2(m-1)\ge10$ segments. With the split exterior edges, the two rims contribute at least fourteen belt cells. Thus 118 is minimal for this particular two-reflection construction with five-quad exterior patches and the specified four-layer fill. This gives no lower bound on unrestricted mesh size.

## Independent trace weights and exact arithmetic

In reference space use singleton weight one on all four external triangles. Use edge weights $w_I/h_I,w_J/h_J$ and $w_U/h_U,w_V/h_V$. The split on $IJ$ is fixed pointwise by reflection in $y=0$ and the split on $UV$ by reflection in $x=0$. Neither of these split points belongs to the four-edge rim of the separating disk. Consequently no equality between opposite singleton ratios is needed.

Transport a point with reference barycentric coordinates $\lambda_i$ to the normalized physical combination with weights $\lambda_i h_i$. This is a nonsingular projectivity with denominator $\sum_i \lambda_i h_i>0$ on the whole reference tetrahedron. In particular any positive choice works, including arbitrarily unbalanced ratios. Each triangular template is defined by normalized barycentric weights, so the physical singleton and edge weights are exactly the eight prescribed values. The implementation applies this transformation to homogeneous representatives and defers normalization, which is equivalent to transporting every finished cell.

The [construction](saddle.py), [certificate program](check_saddle.py) and [record](saddle.json) use exact rational arithmetic. The unit instance has volume $2/3$, minimum cell volume $11/442368$, and 6,903 pairwise closed-cell checks. Further cases change both patch counts, vary all weights and test a strongly unbalanced projectivity on a skew input tetrahedron. The certificate checks every single-cell query against its block. This is a mathematical proof and finite audit for review, without Lean formalization.
