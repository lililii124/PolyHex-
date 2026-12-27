# Preserving adjacent quadrilaterals through a pair of triangular prisms

**Proposed local lemma.** Suppose a closed embedded polyhedral solid has a point $O$ strictly inside every oriented boundary half-space, and its entire boundary is a face-to-face quadrangulation by an even number $F$ of strictly convex planar quadrilaterals. A construction by the blocks below uses $1059F$ convex hexahedra with planar faces. Each prescribed quadrilateral is a single facet. It uses rational points if the input and kernel are rational. There is no lower bound on angles or edge-length ratios.

This is a research note for review. The unspecialized construction is [prism.py](prism.py) with no modes selected. The [integer warped bicuboid](warped.json) also admits an optimized schedule, checked separately. Neither geometric statement is claimed as a new Lean theorem.

## 1. Matching and coning

Radial projection from $O$ identifies the shell with a sphere. A generic ray can cross a face only outwards. Approximation by generic segments and strict inwardness give radial visibility also for boundary edges and vertices. The face pyramids form a conforming decomposition. The vertex graph is bipartite because each cycle on the sphere is a mod-two sum of quadrilaterals.

The connected face graph is four-regular. A nontrivial cut is a nonempty mod-two cycle of the simple boundary graph and has at least four edges. For a nonempty deleted set $S$, each odd component sends at least four edges into $S$, and there are only $4|S|$ such edges available. The empty set is handled by even order. Tutte's criterion supplies an adjacent perfect matching. This argument is also in [PolyHex, matching on the sphere](https://github.com/lililii124/PolyHex-/blob/v1.2.0/paper/pairs.tex).

Write a matched pair as $ABCD,ABEF$ starting at the black then the white endpoint of their shared edge, reversing one cycle for this notation. Letters denote physical points or their homogeneous lifts $(v,1)$ as indicated. Use the unique positive diagonal relations

$$
 A+c C=b B+d D,\qquad A+c' E=b' B+d' F.
$$

They are obtained by equating the two convex combinations at each diagonal intersection and normalizing the coefficient of $A$ to one. Put $\rho=b'/b$.

Keep the left pyramid. Take $S$ to be the mean of $A,B,E,F,O$ and cone the right pyramid boundary to $S$. This leaves the right end pyramid $ABEFS$ and tetrahedra $ABOS,BEOS,EFOS,FAOS$. Subdivide $ABOS$ from its centroid $R$, then $ABOR$ from its centroid $Q$. These operations take place strictly inside their respective three-cells. No segment of a prescribed quadrilateral is cut.

## 2. The reflection operation

A projective involution interchanges lifted vertex rays by $J\hat v=\mu_v\widehat{v'}$ with $\mu_v>0$ and inverse multiplier at $v'$. All our maps have a three-dimensional positive eigenspace and a one-dimensional negative eigenspace. Use the chart $(\omega+\omega J)=1$, where $\omega$ is last coordinate. A vertex and its image have representatives $\hat v/(1+\mu_v)$ and $\mu_v\widehat{v'}/(1+\mu_v)$. Choose coordinates with the fixed plane horizontal and negative direction vertical. This makes the involution an affine reflection. The two affine charts agree on convexity and intersections throughout the relevant block because both normalizing forms are positive there. The [implementation](reflect.py) keeps the two representatives together and needs no metric normalization.

Let the upper part $U$ be convex with base $D$ in the mirror, and let its upper skin have $u$ quadrilaterals with rim of $b_0$ whole edges. A pole $p$ in its interior and its image $m$ must satisfy

* $(p+m)/2$ is in the relative interior of $D$.
* $2m-p$ lies strictly on the inward side of each non-base supporting plane of $U$.

For an ordinary symmetric convex block, take any interior positive-height $p$. Its projected center is interior, and comparison of a positive-height supporting point with its reflection shows that the outward support normal has nonnegative vertical component. Thus going down from $m$ preserves the required strict inequalities. The code takes a weighted mean of the upper and mirrored vertices with weights two and one.

For an upper point $v$ put $q(v)=(v+p)/2$ and let $r(v)$ be the intersection of the line $m q(v)$ with the mirror. For each upper quadrilateral $G$ use the two frusta from $G$ to $q(G)$ and from $q(G)$ to $r(G)$ and their reflected copies. For every rim edge join the columns with successive levels $v,q(v),r(v),Jq(v)$. This gives $4u+b_0$ cells. Each frustum cuts the four extreme rays of a convex cone by two planes in strictly ordered positive positions. The projections are one-to-one on the upper skin because $m$ violates only the base inequality of $q(U)$ and is strictly inward at all other supporting planes. This is exactly the second pole condition after undoing $q$.

For coverage, set the projected center to zero and the pole height to $\eta$. The parts left between the layers at heights $0\le y\le\eta/2$ lie between $(1+y/\eta)D/3$ and $(1-y/\eta)D$. Their difference splits into the radial sectors of the rim edges. In each sector the radial scale and height have the convex profile $(1,0),(1/2,\eta/2),(1/3,0),(1/2,-\eta/2)$. Splitting the positive radial scale between the two edge endpoints gives the other interval coordinate of a convex hexahedron with planar faces. Adjacent sectors agree even for collinear rim edges. These are the two layers and belt of [PolyHex, reflection filling](https://github.com/lililii124/PolyHex-/blob/v1.2.0/paper/reflection.tex). The argument after the support test uses convexity only of the upper half. This point matters in Section 5 below.

## 3. Triangular traces

For physical triangle $(s,i,j)$ define $V(a,b,c)$ by normalized positive-weight barycentric coordinates proportional to $(a h,b w_i,c w_j)$. Here $s$ is the singleton and the only boundary split is at $M=V(0,1,1)$ on $ij$. Given an outside four-cycle and an inside four-cycle, a ring has the inner quadrilateral and the four panels joining corresponding edges.

* The short patch has outer cycle $(s,i,M,j)$ and inner vertices $V(4,1,1),V(1,2,1),V(2,7,7),V(1,1,2)$. It consists of five quadrilaterals.
* The long patch uses two half patches. One has outer cycle $(s,i,M,V(2,1,1))$ and inner vertices $V(6,3,1),V(2,7,1),V(2,5,3),V(5,3,2)$. Interchange $i,j$ and their weights for the other half. The ten quadrilaterals expose a two-edge median along the mirror for the exchange of the weighted endpoint lifts.

The unit-weight versions pass the exact planar subdivision test in [regression.py](regression.py) with minimum squared sine $1/10$ on the particular right reference triangle. Positive diagonal changes of barycentric coordinates are projective automorphisms of the triangle, proving validity for arbitrary positive weights. The angle bound is only a reference check. An involution transporting a triangle multiplies its three physical weights by the corresponding homogeneous multipliers. Common scaling on a triangle has no effect.

A monochromatic triangle can use a center joined to all three corners and one long patch per subtriangle with that center as singleton. For a reflection exchanging two corners, a symmetric weighted center and consistent endpoint weights give a three-edge mirror trace. When the two incident blocks use the same exchange, one may instead divide from the fixed corner to the fixed point on the exchanged edge and put a short patch on each half with this fixed point as singleton.

## 4. Each end pyramid

For $ABCDO$ write $\bar A=A$, $\bar B=bB$, $\bar C=cC$, $\bar D=dD$ in homogeneous coordinates. Set

$$
 V=\bar C-\bar B=\bar D-\bar A,\quad
 T=\bar A+\bar B+O,\quad X_*=\bar A+T,\quad Y_*=\bar B+T.
$$

Normalize $X_*,Y_*$ to get $X,Y$ on $ABO$ with denominators $w_X=3+b,\ w_Y=2+2b$. In the basis $(\bar A,\bar B,V,T)$ the cone on the triangular prism $ABCDXY$ is

$$
 a,b_1,z,t\ge 0,\qquad a+b_1\ge z+t.
$$

Indeed slicing by $a+b_1=1$ gives the product of an interval and a triangle. The rays of $O$ have coordinates $(-1,-1,0,1)$. The strictly visible facets are the two triangular ends and $DCYX$. The resulting pieces are the prism, the pyramid $ODCYX$, and tetrahedra $ADOX,BCOY$. The prism has the entire old quadrilateral and the opening $ABYX$ as facets. The rest of $ABO$ consists of $AXO,BYO,XYO$.

On the prism exchange $V,T$ fixing $\bar A,\bar B$. On the top pyramid use the same exchange of weighted pairs $\bar D,X_*$ and $\bar C,Y_*$ on its quadrilateral base and fix $O$. The relation $\bar C-\bar D=Y_*-X_*$ makes this well-defined. On each side tetrahedron exchange its one pair and fix the two remaining vertices. These involutions agree on common faces. Denote the fixed points of the two exchanged edges by $M_D,M_C$.

The prism retains $ABCD$ whole. Split $DCYX$ from $M_D$ to $M_C$. Use long patches on $ADX,BCY,ODX$ with singleton the fixed vertex and endpoint lifts as above. Divide $OCY$ at $M_C$ and use the short patches on its halves with singleton $M_C$ and unit weights on $OC$ for the initial pyramid. This describes the internal traces. On the three exterior triangles $OAD,OCD,OCB$ use long patches with unit weights on every vertex and split $OA,OC,OC$ respectively. Reflection specifies the three remaining triangles on $ABO$. The result has singleton weights $w_X/d,w_X/d,1$ on $X,X,B$ respectively, and the weights on the split edges are $(1,1),(1,w_Y/c),(1,w_Y/c)$ in the orders $OA,OY,OY$.

Use the same prescription on $ABEFS$, replacing $O,C,D$ by $S,E,F$ and using primed lifts. Prescribe the weights on $S,A,E,F,B$ on its three exposed triangles as $1,1,c'/c,d'/d,\rho$ respectively. On $SE$ in the internal short patch use $1,c'/c$. The fixed patches on each pyramid use their own weighted lifts and singleton one. Multiplication by the reflection factors shows that the second opening and the three adjoining patches are exactly the images of the first ones under the frame transport $A\mapsto A,\ B\mapsto\rho B,\ O\mapsto S$ on lifts.

## 5. Transferring the opening

The subdivision from Section 1 supplies the following blocks. Each displayed exchange fixes the other frame vertices.

| Block | Region | Exchange |
|---|---|---|
| Pass | $ABQO\cup AQRO$ | $B\leftrightarrow R$ across $AQO$ |
| Turn | $AROS$ | $O\leftrightarrow S$ |
| Transfer | $ABRS$ | $R\mapsto\rho B$ and inverse |
| Residual | $RBOS$ | $O\leftrightarrow S$ |
| Fold | $ABQR\cup OBQR$ | $A\leftrightarrow O$ across $BQR$ |

Pass, turn and transfer carry the whole trace successively on $ABO,ARO,ARS,ABS$. In particular one never needs two disjoint boundary faces as opposite facets of a single cell. The side traces are given by these rules.

* On $ABQ,OBQ,AQR,OQR$ use short unit patches splitting $BQ$ or $QR$. Pass permutes them in pairs, as does fold.
* On $ARB,ORB,SRB$ use long patches with split edge $RB$ of weights $(1,\rho)$ and singleton weight one. These match transfer, fold and residual.
* On $ROS,BOS$ use long patches with split edge $OS$ of unit weights and singleton one. On $AOS$ use the full monochromatic centroid fan with unit weights.

Pass and fold need the two pole tests of Section 2. For both, the mirror is the plane of $IQJ$ and the two apices satisfy $U+U'=4Q-I-J$ in physical coordinates. This follows from $4Q=A+B+O+R$. The two tetrahedra on opposite sides are exchanged by an affine reflection fixing the base pointwise, possibly oblique in the original coordinates. Take $p=(U+3I+3Q+3J)/10$ and its image $m$. The projected point is $(I+2Q+J)/4$ and $2m-p$ has barycentric coordinates $(-3,1,11,1)/10$ in $(U,I,Q,J)$. All three non-base inequalities are strict. This check does not require convexity of the union.

## 6. The remaining three tetrahedra

Write them as $OSXY$ with $(X,Y)=(A,F),(E,F),(E,B)$, reusing $X,Y$ locally. Let $(k,h)$ be $(1,d'/d),(c'/c,d'/d),(c'/c,\rho)$ respectively. The faces $OXY,OSY$ have unit long patches splitting $OX,OS$. Face $SXY$ has the long patch with weights $(1,k,h)$ on $S,X,Y$. On $OSX$ the centroid $G$ gives three long patches with singleton $G$ of weight one and endpoint weights $(1,1),(1,1),(1,k)$ on $OS,OX,SX$. In particular both copies of $OSE$ agree and $OSA$ agrees with the turn.

Cone the centroid fan to $Y$. A tetrahedron denoted $IJ|UV$ exchanges the lifts $w_U U,w_V V$, fixing $I,J$. Put long patches on its four facets. The two triangles over $IJ$ have singleton weights $w_U,w_V$, while those over $UV$ have singleton weights $h_I,h_J$. The entry list below fixes all eight weights up to the stated scaling of individual triangles.

| Piece | $w_I,w_J$ | $w_U,w_V$ | $h_I,h_J$ |
|---|---|---|---|
| $OS\mid YG$ | $1,1$ | $1,1$ | $1,1/k$ |
| $YG\mid OX$ | $1,1$ | $1,1$ | $1,1$ |
| $YG\mid SX$ | $1,1$ | $1/k,1$ | $h/k,1/k$ |

The internal faces $OYG,SYG,XYG$ have weights one on $YG$ and singleton weights $1,1/k,1$. The last row gives $(1,k,h)$ on $SXY$ after multiplication by $k$. This verifies every face of the fan without requiring a common projective chart on the entire complex.

## 7. Count and closure

| Piece | Multiplicity per pair | Upper quadrilaterals | Rim edges | Cells per piece |
|---|---:|---:|---:|---:|
| Prism | 2 | 12 | 6 | 54 |
| Top | 2 | 21 | 4 | 88 |
| Left | 2 | 20 | 6 | 86 |
| Right | 2 | 20 | 4 | 84 |
| Pass | 1 | 41 | 4 | 168 |
| Turn | 1 | 51 | 6 | 210 |
| Transfer | 1 | 41 | 6 | 170 |
| Residual and fold | 2 | 20 | 6 | 86 |
| Fan tetrahedron | 9 | 20 | 6 | 86 |

The total is $2(312)+168+210+170+2(86)+9(86)=2118$ per pair. Every outer cone triangle on an unpaired original edge has its canonical unit-weight patch. At lower-dimensional contacts the black radial edges are bisected consistently and white radial edges remain whole. All original quadrilateral edges remain whole. Gluing is along common subcomplexes. No assertion about globally disjoint routes is used.

**Oriented coverage argument.** This also explains the independent checks on actual cell coordinates. Suppose positively oriented convex cells have whole facets paired with opposite oriented vertex cycles, except for exactly the outward faces of the given solid. Intersect a generic oriented ray from a point off the facets with the cell boundaries. Signed crossings cancel on paired facets, so the number of cell interiors containing the point equals the indicator of the solid. This rules out interior overlap by openness. Taking closures gives exact coverage and no protrusions.

For two closed cells meeting at a point $x$ in the relative interior of their intersection, take a small ball disjoint from every cell and facet not containing $x$. The interior of the solid in a sufficiently small ball is connected by the local PL ball or half-ball property. Join points of the two cell interiors there by a generic path avoiding all cell edges and vertices and transverse to the facets. At a crossing of a facet interior the paired cell occupies the other side locally. No third cell interior can intervene. The crossed facet contains $x$, so the minimal face at $x$ is the same in the two adjacent cells. Propagating along the path proves equality of the two minimal faces. This face lies in the intersection and contains it by relative interior. This proves whole-face conformity including vertices and edges. In particular [check.py](check.py) does not have to store or compare all cross-block cell pairs.

## 8. Optional compression

[plan.py](plan.py) associates one black endpoint weight $K_X$ with $OX$ and one singleton weight per unpaired edge. The first constraint is $K_E=K_C c'/c$. On the target end the three singleton weights are the source values multiplied by $d'/d,d'/d,\rho$. For $OSXY$ use weights $1,1,K_X$ on $O,S,X$ and choose an exchange $OS,OX$ or $SX$ fixing $Y$. The two transported singleton weights have to be equal. The fixed mixed face requires the long patch. An exchanged pair can use short patches unless a linked interface requires long ones. The monochromatic trace can be short when both neighbors use the same exchange, and otherwise uses the full weighted fan.

These are multiplicative constraints. Propagate ratios on each component and reject inconsistent cycles. Propagate the long-patch requirement along the same links. The default universal construction is available without solving these constraints. The earlier search using [plan.py](plan.py) tested both colorings and all 20 matchings for the benchmark, with up to two changes from the $OS$ choice. Of 40 colored matchings, 24 had an accepted schedule in that search. The [selected schedule](fast.json) uses 7,530 cells. The geometric certificate [report.json](report.json) is obtained by reconstructing all 80 blocks individually, including 396,985 exact closed-cell comparisons within the blocks. For the updated [solver](solve.py), the new cost bounds and the scope of the restricted optimum, see [Relay.md](Relay.md).
