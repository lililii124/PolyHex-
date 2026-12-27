# An exact local six-cell criterion for a quadrilateral inset

## Statement

Let $H$ be a convex cube-type hexahedron with planar facets. Denote the top by $C_0C_1C_2C_3$, the opposite facet by $B_0B_1B_2B_3$, and the connecting edges by $B_i C_i$. Prescribe a strictly interior planar quadrilateral $K_0K_1K_2K_3$ on the top and four panels $C_iC_jK_jK_i$ with $j=i+1\bmod 4$. These five quadrilaterals must be strictly convex and form a face-to-face tiling. Keep the other five facets whole. We consider face-to-face meshes of convex cube-type hexahedra with planar facets, with arbitrary real interior points.

**Proposed theorem.** The three tests in Sections 3 and 4 are necessary and sufficient for a six-cell mesh. If they pass, the minimum is six. If any test fails, at least nine cells are required. The construction is rational for rational input. This is a mathematical proof for review with exact arithmetic checks. It has not been formalized in Lean.

The solver [six.py](six.py) constructs and checks all six cells when the answer is positive. [six_cases.py](six_cases.py) provides tests. No optimization, tolerance or bounded coordinate search is used.

## 1. The only possible six-cell topology

Call an incident cell the owner of each boundary facet. The bottom and the four intact sides must have distinct owners $D,S_0,S_1,S_2,S_3$, with $S_i$ on $B_i B_j C_j C_i$. Indeed, if one cell owns two incident facets at a bottom corner, it contains two edges of the third. The convex hull of these edges meets the relative interior of that third facet, forcing ownership by conformity. Propagation around the bottom forces all eight original vertices in one cell. Two opposite sides would do the same. The whole hexahedron could then only be one cell, contradicting the prescribed top.

Each cell owns at most one top tile since the top is a supporting plane. A side owner can only own its corresponding panel, because it already contains its outer top edge. The bottom owner cannot contain an outer top corner. Together with the bottom this would force an entire side through a diagonal. Its only possible top tile would be the central one.

In a mesh of at most six cells, at least three side owners own their panels. If $D$ owned the center, then for each such $S_i$ their common face would contain $B_iB_j$ and $K_iK_j$ and would have to be a facet. In $S_i$ this facet and the top panel meet the intact side along opposite edges, so they are opposite facets of the combinatorial cube. This contradicts sharing $K_iK_j$. Thus $D$ owns no top tile, proving the lower bound six. With exactly six, all four $S_i$ own their corresponding panels and the sixth cell $X$ owns the center.

At a boundary vertex with boundary valence three the spherical link is a triangulated disk with three boundary vertices and $r$ interior vertices. Euler's formula gives $1+2r$ triangles, one per incident cell. At $B_i$ the only possible cells are $D,S_{i-1},S_i$ and $X$, since a nonincident side owner would contain a third vertex of the bottom. At $K_i$ they are $S_{i-1},S_i,X$ and $D$, since each other side owner's top contact is precisely its own panel. Thus in either case there are exactly three incident cells. The link has one interior vertex and each pair shares a quadrilateral.

In particular $S_{i-1}$ and $S_i$ share the quadrilateral with vertices $B_i,C_i,K_i,V_i$ in that order. Its fourth vertex is connected to $B_i$ and $K_i$ by the interior edges in the two links. Thus $D$ has opposite facets $B,V$ and $X$ has opposite facets $K,V$ with those very same $V_i$. The four $V_i$ are distinct interior vertices. A further boundary vertex would subdivide the prescribed boundary, and none of the twelve prescribed vertices is available at this interior edge. This proves the forced topology.

## 2. Coordinates

Use homogeneous representatives in a chart making $C$ and $B$ parallel. For instance, normalize by the sum $w$ of nonnegative support forms of the two opposite facets. Let $z$ equal the top's support form, normalized so that the top is at zero and the bottom at one in this chart. Then $w=1$ at all our original affine representatives. In vector identities, use capital letters for these representatives.

Planarity and strict convexity of the original side give

$$
 B_j-B_i=s_i(C_j-C_i),\qquad s_i>0.
$$

Write $D_i$ for any positive-inward affine support of top edge $C_iC_j$ on the top plane.

## 3. Two tests on the inset

**Test 1.** Starting with $h_0=1$, propagate

$$
 h_{i+1}=h_i\,D_i(K_j)/D_i(K_i).
$$

Require $h_4=1$.

**Test 2.** Fit the unique affine functional $g$ on the top satisfying $g(K_i)=h_i$ at the first three corners. Require the same equality at the fourth.

For necessity take a six-cell mesh. The line $B_iV_i$ meets the top at $L_i=C_i+p_i(K_i-C_i)$, with $p_i>1$. Indeed the extrapolation is past $V_i$ since its depth is strictly between zero and one. In the strictly convex quadrilateral $B_iC_iK_iV_i$ the top line is met beyond $K_i$. The bottom cell's side intersects the top along a line parallel to $B_iB_j$ and hence to $C_iC_j$. That line contains both $L_i,L_j$, even when these points coincide.

Consequently $p_iD_i(K_i)=p_jD_i(K_j)$, which gives Test 1 and $h_i=p_0/p_i$.

Let $f$ be the restriction to the top of an affine support of the plane of $V$, positive on the four $K_i$. On the projective line through $K_iK_j$, this function and $p_i D_i(K_i)-D_i$ are proportional. Indeed both vanish where that line meets the projective line through $V_iV_j$, which lies both on the plane of $V$ and on the bottom side plane. These two lines in the planar facet $K_iK_jV_jV_i$ are distinct. The conclusion includes parallel lines by homogeneous evaluation at their point at infinity. It follows that

$$
 \frac{f(K_i)}{f(K_j)}
 =\frac{1-1/p_i}{1-1/p_j}.
$$

Rescaling $f$ therefore gives $f(K_i)=1-1/p_i$ at every corner. Then $p_0(1-f)$ supplies the affine function of Test 2.

Conversely, after the two tests, $g(C_i)>0$ for every $i$. To see this, $g$ on $K_iK_j$ is proportional to $D_i$ by Test 1. Thus the projective intersection of corresponding edge lines of $C,K$ is on $g=0$. The line $g=0$ cannot coincide with a whole edge line of $C$, since its neighboring intersection point on the next edge would have to be $C_j$, excluded by strict convexity of the next panel. On each $C$ edge the two endpoints have the same nonzero sign under $g$, as both are strictly on the same side of the corresponding $K$ edge. All four signs are positive because the $K_i$ are inside. A constant $g$ means $g=0$ is the line at infinity.

Use $g_i=g(C_i)$, $d_i=1/g_i$, $e_i=1/h_i$, $C_i^*=C_i/g_i$, $K_i^*=K_i/h_i$. The corresponding edge lines have a common point at infinity in the new top chart, giving

$$
 K_j^*-K_i^*=\rho_i(C_j^*-C_i^*),\qquad \rho_i>0.
$$

The directions agree by convexity of the panels in this positive chart. Thus Tests 1 and 2 amount to parallel edges in some projective top chart. The next test still depends on the actual bottom geometry.

## 4. A finite strict positivity test

Extend $g$ to any homogeneous linear form $G_0$ on the four-dimensional space. Set

$$
 \bar b_i=G_0(B_i)-\min_k G_0(B_k),\quad
 \bar\delta=\min_k e_k,\quad
 \bar\alpha_i=(e_i-\bar\delta)/d_i,\qquad
 \bar\beta_i=\bar\alpha_i+
    (\rho_i-\bar\alpha_i)\bar b_i d_i/s_i.
$$

**Test 3.** For each $i$, require $\bar\beta_i>0$ or $\bar\alpha_i=\bar b_i=0$.

To construct the mesh when the tests pass, choose a sufficiently small positive $\epsilon<\bar\delta$ and put

$$
 b_i=\bar b_i+\epsilon,\quad
 \delta=\bar\delta-\epsilon,\quad
 \alpha_i=(e_i-\delta)/d_i,\qquad
 \beta_i=\alpha_i+(\rho_i-\alpha_i)b_i d_i/s_i .
$$

For small $\epsilon$ all $\beta_i$ are positive, by continuity and by $\alpha_i<\rho_i$ near the exceptional zero pairs. Halving from $\bar\delta/2$ until all signs are positive terminates. The chart

$$
 G=G_0+(\epsilon-\min_k G_0(B_k))z
$$

is strictly positive at all vertices and hence on the entire original hexahedron. In the chart $G=1$ form

$$
 B_i^*=B_i/b_i,\qquad V_i^*=K_i^*+\alpha_i(B_i^*-C_i^*).
$$

In this chart $w-z$ takes values $0,d_i,e_i,\delta$ on $B_i^*,C_i^*,K_i^*,V_i^*$ respectively. The $V_i^*$ therefore lie on a plane parallel to $B^*$. Both $V_i^*,V_j^*$ are on the plane through $K_i^*,K_j^*$ parallel to the original side plane. Thus their difference is a multiple of $B_j^*-B_i^*$. In fact

$$
 V_j^*-V_i^*=\beta_i(B_j^*-B_i^*).
$$

For the scalar, expand the two sides in directions $C_j^*-C_i^*$ and $B_j^*-C_j^*$. The first coefficient of $B_j^*-B_i^*$ is $s_i/(b_i d_i)$ by Section 2. The first coefficient of the left side is $\rho_i-\alpha_i+\alpha_i s_i/(b_i d_i)$, yielding the stated formula.

### Why Test 3 is necessary

For any six-cell mesh, scale the homogeneous lift of its interior corner to depth one. The common end plane gives a unique representation

$$
 V_i^\#=B_i-a_i C_i+v_i K_i,\qquad
 v_i>a_i>0,\qquad p_i=v_i/(v_i-a_i).
$$

Indeed $V_i^\#-B_i$ is a positive multiple of $L_i$ from Section 3. Coplanarity of the $K$ side shows that

$$
 (s_i-a_j)C_j-(s_i-a_i)C_i\in\operatorname{span}(K_i,K_j).
$$

This follows by subtracting $V_i^\#$ from $V_j^\#$ and using depth. In the starred top chart the vector on the left lies on both projective edge lines or is zero. It must vanish under $g$. Therefore $a_jg_j-a_i g_i=s_i(g_j-g_i)=G_0(B_j)-G_0(B_i)$. There is an extension $G$ of $g$ with $b_i=G(B_i)=a_i g_i>0$ for all four corners. After normalizing $V_i^\#$ by $G(V_i^\#)=v_i h_i$, we obtain exactly the construction above with $\delta=1/p_0$ and $0<\delta<\bar\delta$. Indeed $1/(p_i h_i)=1/p_0$. Strict convexity of the bottom side requires each $\beta_i>0$.

Now $b_i>\bar b_i$ and $\alpha_i>\bar\alpha_i$ for any such choice. If a nonexceptional $\bar\beta_i\le0$, necessarily $\bar\alpha_i>\rho_i$ and $\bar b_i d_i/s_i>1$. In that range increasing either $b_i$ or $\alpha_i$ strictly decreases $\beta_i$. This rules out all valid choices and proves necessity.

## 5. Geometry of the six cells

Drop stars in this paragraph. The $K$ and $V$ polygons are strictly convex. For $V$ this follows from its parallel positive edge correspondence with $B$. The eight points $B,V$ give a convex hexahedron since both caps are parallel with corresponding positively parallel edges. For the hexahedron $K,V$, its four side planes are the inward parallel translates of the four original side planes. For each translated side the nonincident $K$ vertices are strictly inward, by the orientation of the top edges. The nonincident $V$ vertices are also strictly inward by comparison of the signs of adjacent $V$ edges with the positively parallel $B$ edges. The top and bottom planes of this inner hexahedron strictly separate their opposite vertices by $z$ and $w-z$, respectively.

Each side cell has exterior side $B_i B_j C_j C_i$, top panel $C_i C_j K_j K_i$, faces shared with $D,X$, and end quadrilaterals $B_i C_i K_i V_i$ and $B_j C_j K_j V_j$. These ends are strictly convex trapezoids since each short connector is positively parallel to the corresponding original rail. The end plane at $i$ puts $C_j,K_j$ strictly on one side by the panel. It puts $B_j$ there as well by the original side, and $V_j$ by $\beta_i>0$. The argument at $j$ is identical. The original and translated side planes are opposite strict supports. The top plane is a strict support. The last plane $B_i B_j V_j V_i$ puts $C_i,C_j$ on the same strict side since it cuts the original side plane along its bottom edge. The two trapezoids then place $K_i,K_j$ on that same side.

All six cells have the specified planar cube incidences with strict off-facet tests. Their shared facets have opposite orientations, and the exterior consists of exactly the ten prescribed quadrilaterals. Oriented ray crossing gives multiplicity one inside and zero outside. Alternatively, the executable checks the exact volume and all fifteen pairs of closed cells for every accepted instance. Since $H$ is contained in a positive chart, the inverse projective map preserves the construction. The upper and lower arguments together prove the criterion.

## 6. Seven cells are impossible

Suppose there are seven. As in Section 1, $D$ cannot own a top tile. In the case of seven cells it would still suffice that one side owns its own panel, and at least two do if $D$ owns $K$. Write $X$ for the owner of $K$ and $Y$ for the remaining cell. At most one side owner can fail to own its panel. If $S_i$ fails, $Y$ owns that panel. Then exactly three cells contain $C_i$, namely $S_{i-1},S_i,Y$. The other side owners and $X$ have top tiles missing $C_i$, and $D$ cannot contain an outer top corner. But a boundary vertex with four incident boundary edges has an even number of incident cells, by the same link count as in Section 1. This contradiction shows that all four sides own their own panels. The same parity count now excludes $Y$ from all $C_i$, since each such vertex already belongs to the two adjacent side owners.

At $B_i$, only $X,Y$ could join the three mandatory cells. By parity they must do so together or both stay away. In the five-cell case the link is a triangulated disk with three boundary vertices and two interior vertices. The three boundary edges belong to three different triangles. Each of the two remaining triangles must contain exactly one boundary vertex. It has only two available interior vertices and cannot contain two boundary vertices since every pair already spans a boundary edge. These two triangles use different boundary vertices, since otherwise their three vertices would coincide. Thus $X,Y$ each contain a different original edge out of $B_i$. The edge to $C_i$ is excluded, leaving the two edges to $B_{i-1}, B_{i+1}$. At both neighbors parity again forces $X,Y$ to occur together. Both cells would then contain three bottom vertices, forcing ownership of the bottom. Accordingly $X,Y$ miss every $B_i$.

At $K_i$ only $D,Y$ could join the three required owners. The same argument excludes the edge to $C_i$ and forces both neighbors $K_{i-1},K_{i+1}$ in both extra cells, contradicting ownership of the center by $X$. Thus $Y$ has no boundary vertices at all. Its six facets need six distinct neighbors, so it shares a facet with every side owner. Each side owner already has six boundary vertices and can share at most two vertices with $Y$. This final contradiction excludes seven cells for every strict inset in the stated model.

## 7. Eight cells are impossible

A side owner cannot contain a third outer top corner even when it owns no panel. It would intersect the top plane in a facet containing three outer corners, contrary to the prescribed subdivision. The bottom owner cannot own the center because at least one side would still own its own panel. Thus a sixth distinct cell $X$ owns the center. At most two sides miss their own panels.

If two sides miss, both extra cells own the two corresponding panels. A vertex $C_i$ between a missing and a retained panel would belong to exactly three cells, contrary to even parity. If one side misses, say $S_0$, a new cell owns that panel and only one more cell $Z$ is available. By parity $Z$ must then contain $C_0,C_1$. The link at $C_0$ has four boundary vertices and four triangles, hence one interior vertex. The triangle of $Z$ uses no boundary edge as $Z$ owns no prescribed facet. It must therefore use the unique interior vertex and two opposite boundary vertices. One of these corresponds to $C_0C_1$, so the other corresponds to $C_0C_3$. Then $Z$ contains three outer top corners, which is impossible.

Consequently each side owns its panel, leaving two cells $Y,Z$ without boundary facets. At any outer top corner the extra cells could occur only together. In the resulting four-triangle link each would need the interior vertex and a diagonal between opposite boundary vertices. Distinct diagonals cannot both occur in a triangulated disk, and the same diagonal would give identical triangles. Thus neither extra cell meets any outer top corner.

At a bottom corner the only potential additional cells are $X,Y,Z$, so parity permits either zero or two of these. If two occur, the five-triangle argument of Section 6 forces both incident bottom edges to have an additional owner, one on each edge. At either neighbor the same argument applies. Going around the bottom shows all four edges require additional cells. No such cell can cover two edges, as three bottom vertices would force ownership of the entire bottom. There are only three available additional cells. This excludes them all from the bottom corners. At the four $K_i$ the same argument works with additional cells $D,Y,Z$ and central edges in place of bottom edges. Neither $Y$ nor $Z$ can therefore have any boundary vertices. Each needs six neighbors but can share no facet with any of the four side owners, each of which has at most two available interior vertices. This excludes eight cells.
