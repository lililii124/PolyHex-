# Filling a complete fan around an edge

Suppose the tetrahedra $OSXY$, one per successive link edge $XY$ of an interior edge $OS$, form an embedded closed star. On each triangle $OXY$ prescribe a face-to-face tiling by strictly convex planar quadrilaterals, agreeing on the common edges $OX$. Prescribe the image tiling on $SXY$ under the affine map exchanging $O,S$ and fixing $X,Y$. The maps are defined separately on the tetrahedra. They agree on common triangles $OSX$, even when the link is nonplanar.

If $u$ is the total number of upper quadrilaterals and $b$ counts link segments after all prescribed splits, the star admits a filling with $4u+b$ strictly convex planar-faced hexahedra. Rational data give rational vertices.

## One sector

Write a point of $OSXY$ using barycentric coordinates $\lambda$. Set $t=\lambda_X+\lambda_Y$ and $z=\lambda_O-\lambda_S$. The sector is described by $0\le t\le1$, $|z|\le1-t$ and $0\le\lambda_X\le t$. Its upper skin is $z=1-t$. In these coordinates the involution sends $z$ to $-z$. The two poles $p=(2O+S)/3$ and $m=(O+2S)/3$ have axial heights $1/3$ and $-1/3$.

For each skin vertex $v$ set $q(v)=(v+p)/2$ and let $r(v)$ be the intersection of the line $m q(v)$ with $z=0$. Over each quadrilateral $G$ use the frusta $G$ to $q(G)$ and $q(G)$ to $r(G)$, together with their reflected copies. The first frustum truncates a convex pyramid at parameter $1/2$. The second truncates one with apex $m$ by a plane strictly separating $m$ from $q(G)$, since $q(G)$ has $z\ge1/6$. Both frusta have cube incidence, planar facets and strict convexity. The pyramids over each tiled cap partition the corresponding full triangular pyramid, so the same holds after truncation.

In the $(t,z)$ plane the first layer has upper boundary $1-t$ and lower boundary $\max(2/3-t,(1-t)/3)$. The second layer has $0\le t\le1/2$ and $\max(0,t-1/3)\le z\le2/3-t$. These formulas follow by using the two cap lines and the lines from the relevant pole through the link endpoints of the cap. The remaining region, including both signs of $z$, has the convex profile

$$
(1,0),\quad(1/2,1/6),\quad(1/3,0),\quad(1/2,-1/6).
$$

Divide it according to the link segments. A segment with endpoint parameters $\alpha<\beta$ contributes the region $\alpha t\le\lambda_X\le\beta t$ over this profile. Since $t>0$ throughout, this is a convex hexahedron with planar faces. Its four levels on either ray are precisely the original link vertex, its $q$ and $r$ images, and its reflected $q$ image. Thus these belt cells agree on entire facets with the frusta and one another.

## Gluing

On a sector wall $OSX$, the layers depend only on $O,S$ and the subdivision of $OX$. Each subedge sweeps four quadrilaterals, and the belt supplies the single quadrilateral at $X$. Both incident sectors use exactly these wall faces. Along $OS$ the ordered vertices are $O,q(O),r(O),q(S),S$. Thus all common walls and lower-dimensional contacts agree. Summing the four cells per upper quadrilateral and one belt cell per link segment gives the asserted count.

## Application

For a compatible Relay pair with a nontrivial bridge, the five sectors have link $A,R,B,E,F,A$. The upper patches on $OAR,ORB,OBE,OEF,OFA$ have $16,10,5,5,5$ quadrilaterals, respectively. Only $RB$ is split on the link. The second and third weight rows must agree, and the first singleton may be corrected in the end block beforehand. The new filling uses $4(41)+6=170$ cells in place of $108+86+3(64)=386$. The two remaining bridge operations and the prescribed end patches are unchanged.

## Exact count for the new menu on the warped input

The compact menu keeps the face pairing, two colourings, opening and exterior traces in [Relay](Relay.md), changes the triangular prism to [ten extruded cells](Prism10.md), and joins [the two chambers at an end](Weld.md). Each compatible pair with $\rho\ne1$ has cost

$$2(10+90+64)+102+80+110+170=790.$$

On the [fixed input](warped.json) all 40 coloured matchings have $\rho\ne1$ in every pair and contain a nonclosing singleton cycle. The [independent enumeration](family.py) and the trace-injectivity argument in [Relay, Section 7](Relay.md) apply without changing the three exterior rows. The new weight at $B$ is on an internal face only. A first-row repair adds $238-164=74$. If one of the last two rows fails, the required alternative in this menu costs at least $634+172$ in place of $462$, for an increase of at least 344. Thus every recipe in **this compact menu** has at least $5(790)+74=4024$ cells. The [exact witness](axis-report.json) attains this with one first-row repair. No lower bound of 4,024 is claimed for meshes outside this menu.

Here the compact menu means the specific two end constructions with the first-row repair where necessary, the axial or joined bridge dictated by the two later rows and $\rho$, and the specified 64- or 236-cell completions. The implementation compares three ways of assigning weights to find witnesses. The lower argument covers arbitrary positive real weights within these fixed rules.
