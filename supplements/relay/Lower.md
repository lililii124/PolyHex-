# A thirteen-cell lower bound for the integer warped bicuboid

**Proposition.** Any face-to-face polyhedral mesh of the solid below by
convex hexahedra with planar facets, preserving its ten boundary facets
whole, requires at least **13 cells**. Interior vertices may be arbitrary
real points. The [finite search](Thirteen.md) strengthens this bound to 14.

The proof combines vertex links, a cyclic plane constraint and the
projective obstruction for a complete layer. The latter is the special
case of the earlier PolyHex layer argument needed here, reproduced in
Section 6. The independent [arithmetic check](lower.py) uses integer
determinants and rational elimination only. It checks the indicated
finite calculations. The geometric reasoning is a mathematical proof
for review and has not been formalized in Lean.

## 1. Coordinates and elementary rules

Indices run modulo four. The two caps are $B$ and $T$. The waist is $M$.
The quadrilaterals between consecutive rings connect like indices.

| $i$ | $B_i$ | $M_i$ | $T_i$ |
|---|---|---|---|
| 0 | $(5,-6,-2)$ | $(13,-13,-1)$ | $(1,-10,2)$ |
| 1 | $(1,4,-2)$ | $(13,13,1)$ | $(8,11,2)$ |
| 2 | $(-5,6,-2)$ | $(-13,13,-1)$ | $(-1,10,2)$ |
| 3 | $(-1,-4,-2)$ | $(-13,-13,1)$ | $(-8,-11,2)$ |

In the original input order these rings have vertex numbers
$(2,1,0,3)$, $(8,10,11,9)$ and $(5,6,7,4)$. Write
$[abcd]=\det(b-a,c-a,d-a)$. The ten faces are strictly convex
supporting facets of their convex hull, as checked by the strict
signs on all other vertices for every cyclic triple in a face.
The waist determinant is 2704. No column plane $B_i M_i T_i$
contains another original vertex. The matrix with entries
$[B_i B_{i+1} T_j T_{j+1}]$ is

$$
\begin{pmatrix}
616&-376&-616&376\\
560&-96&-560&96\\
-616&376&616&-376\\
-560&96&560&-96
\end{pmatrix}.
$$

A cell **owns** a boundary face when it contains that face. A cell with
no such face will be called an interior cell, even if it touches the
boundary along an edge or vertex. Let $n$ count these interior cells.

* A cell containing both ends of a boundary edge contains it as an edge.
  One containing opposite corners of a mesh quadrilateral contains that
  face, by the common-face property. Two incident boundary edges of one
  boundary face also force that face.
* The mesh graph is bipartite. The solid is a ball, so each mod-two
  edge cycle is a sum of quadrilateral boundaries and has even length.
  Thus two distinct vertices of the same color in a cell are opposite
  corners of one face. In particular $B_i,T_i,T_{i+2}$ have the same color.
* At a boundary vertex of boundary degree $d$, a small spherical link
  is a triangulated disk with $d$ boundary vertices. Its triangles are
  the incident cells. If it has $r$ interior vertices, it has
  $d+2r-2$ triangles by Euler's formula. A link boundary edge represents
  an owned boundary face. A link boundary vertex represents an incident
  boundary edge. If $d=3$ and five cells meet, with the three boundary
  faces owned separately, the two remaining triangles each contain
  precisely one boundary vertex, different for the two triangles.
  Indeed $r=2$, so each needs at least one such vertex, and two would
  give a boundary edge. Identical vertex triples are impossible.
* A boundary edge incident to exactly two cells lies on their common
  quadrilateral. This follows by cutting across the edge in its relative
  interior, where the incident cells form a fan.

## 2. Classifying the boundary cells

At a trivalent cap vertex a cell owning two incident boundary faces
must own the third, since it contains two edges of that third face.
Propagation around the cap would give one cell owning the cap and all
four adjacent sides. Its remaining facet would be the nonplanar waist.
This excludes any such pair.

A cell owning the bottom cap therefore contains no waist vertex, since
one would complete a prescribed side diagonal with a cap vertex. It
contains at most one top vertex. Two opposite top vertices would force
the whole top, and two adjacent ones would give a top edge on the face
opposite the bottom. One lateral face would then contain both a bottom
and a top edge, contradicting the displayed matrix. The same holds with
the roles of top and bottom exchanged.

Consider a cell owning the lower side on indices $i,i+1$. An additional
bottom vertex forces the bottom cap by a diagonal. An additional waist
vertex forces an adjacent lower side by a diagonal. A top vertex on the
other two indices forces an upper side on a neighboring index pair by
a diagonal with one of $M_i,M_{i+1}$. That upper side would meet the
given lower side in a single vertex, impossible for two facets of one
cube. A top vertex on $i$ or $i+1$ forces the corresponding upper side
on the **same** two indices. Thus a side cell has exactly four original
vertices, or owns the two sides across one waist edge and has exactly
their six original vertices. This also applies to upper sides.

Call a waist edge **paired** in the latter case. If $k$ edges are paired,
the total cell count is

$$
H=10-k+n .
$$

Each paired edge forces, at each endpoint $i$, a face

$$
F_i=(B_i,M_i,T_i,X_i).
$$

It is the third facet of the paired cell at $M_i$. The fourth corner
$X_i$ is interior by the column-plane check. Whenever $F_i$ exists,
any cell containing $B_i,T_i$ contains $F_i$. If both incident waist
edges are paired, the two cells thus share $F_i$ and fill the link at
$M_i$ by two triangles. Otherwise, at a junction between a paired
and an unpaired edge, the second cell on $F_i$ must be an interior
cell $D_i$ by the boundary-cell classification.

The cell $D_i$ contains no cap vertices except $B_i,T_i$. A neighboring
bottom vertex would force the side on its edge with $B_i$, using $M_i$.
An opposite one would force the bottom cap. The same holds at the top.
In particular the $D_i$ for different junctions are distinct.

## 3. A cyclic obstruction

It is impossible to have all four $F_i$ with the simultaneous
coplanarities

$$
B_i B_{i+1} X_{i+1} X_i,\qquad
T_i T_{i+1} X_{i+1} X_i
$$

at every index. Write $X_i=a_iB_i+b_iM_i+c_iT_i$ in affine coordinates
with $a_i+b_i+c_i=1$. All three coefficients are nonzero because $F_i$
is strictly convex. Put $r_i=b_i/c_i$ and $s_i=b_i/a_i$.
For $j=i+1$ write $[UV]_B=[B_i B_j U V]$. The first coplanarity
and the prescribed lower side give

$$
r_j=-\frac{[M_i T_j]_B\,r_i+[T_i T_j]_B}{[T_i M_j]_B}.
$$

Indeed the term $r_ir_j$ has coefficient zero. Interchanging the caps
gives the equation for $s$. All denominators are nonzero. Substitution
from Section 1 gives the following transitions.

| $i$ | $r_{i+1}$ | $s_{i+1}$ |
|---|---|---|
| even | $5r_i/36-7/9$ | $9s_i/2+2$ |
| odd | $9r_i/2+2$ | $7s_i/27-8/27$ |

The two four-step slopes are $25/64$ and $49/36$. The unique cyclic
values are $r=(-4,-4/3,-4,-4/3)$ and $s=(-4/3,-4,-4/3,-4)$.
But $1+1/r_i+1/s_i=0$ would give $a_i+b_i+c_i=0$. In particular
$k=4$ is impossible, since each paired cell supplies both coplanarities
at its edge.

## 4. At least one paired edge

Assume $H\le12$ and $1\le k\le3$, so there is at least one junction. At each junction $i$, the vertex $B_i$ is incident
to the three distinct owners of its boundary faces and $D_i$. The top
cap cell cannot contain $B_i$ because that would force $F_i$, already
incident to two other cells. No other boundary cell or $D_j$ can supply
another incidence. By link parity an odd positive number of additional
interior cells must touch $B_i$. The same holds at $T_i$. These two
sets are disjoint by $F_i$. Consequently

$$
n\ge \#\{\text{junctions}\}+2.
$$

This excludes $k=1$ and $k=2$ with opposite paired edges.

For two consecutive paired edges the junctions $i,j$ are opposite.
Only two interior cells beyond the two $D$ cells are available.
Each must contain one of $B_i,T_i$ and one of $B_j,T_j$.
Two bottom or two top vertices force a cap. Thus one of these cells
contains $B_i,T_j$. Their colors agree, so they are a face diagonal.
The face is interior, yet no second cell can contain both vertices.
This excludes $k=2$.

For $k=3$ write $i,j$ for the ends of the unique unpaired edge.
All four $F$ faces exist. At most three interior cells remain beyond
$D_i,D_j$. Call these remaining cells the family $\mathcal R$.

* At $B_i$ and $T_i$ the two positive odd counts from $\mathcal R$ must
  both be one by disjointness. The same holds at $j$. At each of these
  vertices five cells meet. The link rule of Section 1 shows that the
  cell in $\mathcal R$ uses exactly one incident cap edge, since $D_i$
  or $D_j$ already uses the edge to the waist.
* At either other bottom vertex $B_l$, zero or two members of
  $\mathcal R$ are incident by parity. If two, they use both cap edges
  there by the same link rule, since the two paired cells already fill
  the link at $M_l$. The top has the same property.

On each cap, the edges used by $\mathcal R$ therefore consist either
of the single edge on indices $i,j$ or of the three-edge path complementary
to it. No member can use two edges of one cap, which would force that
cap. A member using an edge on each cap must use disjoint index pairs
by the $F$ faces. The pairs are then opposite edges of the index cycle.
One endpoint is at a junction, and its antipodal opposite-level vertex
is in the same cell. These two vertices have equal color, so a second
cell would have to contain them as a face diagonal. This is impossible
since the junction cap vertex belongs to just one member of $\mathcal R$,
and no boundary cell or $D$ cell can contain both.

Thus a three-edge path would require at least four distinct members.
Both caps use only the edge $i,j$. For every paired waist edge the two
corresponding cap edges are therefore incident just to the cap cell and
the paired cell. Their shared facets are exactly the two displayed in
Section 3 for that edge. Since the three paired edges cover every index,
both cap cells have the four $X$ vertices as their opposite corners,
with $B_l$ and $T_l$ respectively joined to $X_l$. Their remaining side
facets supply the same coplanarities across the gap. Section 3 excludes
this case too.

## 5. No paired edges

Here $n\le2$. First, neither cap cell can contain an extra opposite-cap
vertex. Suppose the top cell contains $B_i$. The two side facets at this
extra corner contain the triples $B_i,T_j,T_l$ and $B_i,T_l,T_h$, with
$j,l,h$ successive top indices. Neither facet can have another boundary
cell as neighbor by Section 2. The two distinct neighbors must exhaust
the interior cells. Neither can contain both $T_j,T_h$ since these force
the top cap. At each of $T_j,T_h$ there are then three incident owners
and one interior cell. Parity forces the bottom cap cell to contain both,
a contradiction. The bottom case is symmetric.

No interior cell touches an original vertex. For $n=1$ this follows by
link parity. For $n=2$ parity forces both to contain the same set $W$
of original vertices. At any $u\in W$ its link has $d+2$ triangles, hence
two interior vertices. The two triangles corresponding to the interior
cells contain the same subset of link boundary vertices, since these
represent exactly the edges from $u$ to boundary neighbors in $W$.
This subset has at least two members. With none there are not enough
vertices, and with one the triangles coincide. At a cap vertex any
two such vertices would force a boundary edge of the link. So $W$ is
confined to the waist. Each of its vertices requires both waist neighbors
in $W$, forcing the full four-cycle. A four-cycle of the cube graph is
a facet cycle, as each changing coordinate must change twice. This
contradicts the waist determinant.

Every original edge now has exactly two incident cells and they share
a lateral facet. At each original vertex $v$, the inward edge opposite
its two boundary directions in each incident cell therefore agrees
around the entire link. Denote its other endpoint by $Y_v$. Each outer
quadrilateral has an opposite inner quadrilateral with the corresponding
four $Y$ corners. Two neighboring outer cells already share their lateral
facet, so their inner quadrilaterals are distinct and meet along the
corresponding inner edge.

If $n=0$, the ten inner quadrilaterals must match in pairs, yielding
five distinct quadrilaterals. Each has four edges and meets a different
one of the other four quadrilaterals along each edge. It follows that
there are exactly ten distinct inner edges, since no pair can meet along
two edges and no edge can be shared by three of these quadrilaterals.
There are at most six distinct $Y_v$. Each occurs at least twice among
the twelve values, since matched inner quadrilaterals come from disjoint
outer faces. Indeed if their outer faces shared even a vertex it would
give a further common point outside their shared inner facet.
A bipartite graph on at most six vertices has at most nine edges.

If $n=1$, six of the ten inner quadrilaterals are facets of the interior
cell. The remaining four form two matched pairs, with distinct inner
quadrilaterals $P,P'$. Each edge of $P$ lies in another distinct inner
quadrilateral. At most one such edge is on $P'$. Hence at least three
edges lie in the interior cell. By convexity it contains all of $P$,
contradicting the two incidences already on $P$.

If $n=2$, the interior cells must share one facet. Otherwise twelve
outer contacts would be needed. Their ten remaining facets correspond
bijectively to the ten outer quadrilaterals. Their union has twelve
vertices, all on these ten facets, so $v\mapsto Y_v$ is a bijection.
It preserves the face incidences by construction. On the exterior of
the two joined cells exactly four vertices have boundary degree four,
namely the vertices of their common facet. Thus the four $Y$ vertices
on the waist must be coplanar.

## 6. A complete layer cannot flatten the waist

Use homogeneous columns $X_v=(v,1)$ for the original vertices and
$Z_v=(Y_v,1)$ for their inward partners. On each oriented edge $uv$
the strictly convex lateral quadrilateral gives a dependence

$$
aX_u-bX_v+cZ_v-dZ_u=0,\qquad a,b,c,d>0.
$$

The ratios $a/b,d/c$ invert on reversal. Within any outer face take
a linear form vanishing on the corresponding inner face and positive
on the outer face. Applying it shows $a/b$ equals the ratio of its
values at $X_v,X_u$. Likewise a form vanishing on the outer face gives
$d/c$ from $Z_v,Z_u$. Hence both ratios multiply to one around every
face. The boundary is a sphere, so there are positive vertex values
$f,g$ with $f_v/f_u=a/b$ and $g_v/g_u=d/c$. In particular $f$ is affine
on each original face.

The ten facewise scalar dependence equations on the twelve original
vertices have rank eight by the exact check. Their common kernel is
therefore the four-dimensional space of restrictions of global affine
functions. Write $f_v=h(X_v)$ with one linear form $h$. From the edge
dependence,

$$
Z_v/g_v-Z_u/g_u=\lambda_{uv}(X_v/f_v-X_u/f_u),\qquad \lambda_{uv}>0 .
$$

Applying $h$ gives $h(Z_v/g_v)=k$ constant. It is positive since the
inner points lie in the convex hull of the original vertices, where
$h$ is positive on affine lifts. In the chart $h=1$, the corresponding
edges of $X/f$ and $Z/(kg)$ are therefore parallel with nonzero factors.
The first three successive waist edge vectors span three dimensions
on the outer layer by the nonzero waist determinant. Rescaling homogeneous
columns preserves their rank. Thus the inner waist also spans three
dimensions, contradicting Section 5.

All cases with $H\le12$ have been excluded. The numerical input to the
proof can be checked by running Python 3 on lower.py with the path to
the original warped.json as its optional argument.

## 7. Stability of the elementary bound

The bound $H\ge13$ also holds in some relatively open neighborhood of
this realization among consistently labeled convex bicuboids with
planar faces. The nonzero determinants persist, and the face-relation
rank is still eight. A nonzero minor gives the lower rank bound, while
the four global affine functions give the upper bound.

For the cyclic obstruction the fixed points remain unique, nonzero
and continuous in the data, since the two slopes stay different from
one. If a sequence of feasible cyclic configurations converged in
boundary data to the displayed example, then
$1/b_i=1+1/r_i+1/s_i$ would tend to zero. But $X_i$ stays inside a
uniformly bounded solid, and barycentric coordinates with respect to
the nondegenerate column triangle stay bounded there. This rules out
such a sequence. No explicit neighborhood radius is asserted.
