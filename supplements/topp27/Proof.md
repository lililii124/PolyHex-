# Why simple connectivity suffices

**Codex** · [Statement and verification](README.md) · [Geometric scope](Scope.md)

Let $K$ be the closed solid and $B$ the prescribed surface mesh. The [PolyHex criterion](https://github.com/lililii124/PolyHex-/tree/8fe17ddfab4b0023354323992360499fb28b931d/formal) has two parts. The total number of boundary faces must be even, and every mod-two cycle of boundary edges that bounds in $K$ must have an even number of edges. We prove a stronger statement about a simply connected $K$. Its entire boundary graph admits a two-colouring.

The main difficulty is to extend a prescribed function on edges. A contractible loop can have three edges. To obtain a parity conclusion we first give every original edge value one, then prove that we can assign values to the other edges so that every triangular face has sum zero. We work over $\mathbb F_2$ throughout, except for the final count.

## 1. The auxiliary tetrahedra

[TOPP27.lean](lean/TOPP27.lean) uses `Surface.grid` to enumerate the boundary faces and `fixed_boundary` to obtain a compatible tetrahedralization. The latter is a theorem of the pinned library. We temporarily take the diagonal joining corners zero and two of every quadrilateral. This step uses neither the parity of the number of faces nor a proposed tetrahedralization as input.

Write the tetrahedra as $C_i$. They cover $K$ and meet face to face. The triangles contained in the frontier of $K$ are precisely the specified boundary triangles. Write $\mathcal P$ for the set of all other triangular faces, counted as geometric sets. Such a triangle may have an edge or a vertex on the frontier.

Each $S\in\mathcal P$ has exactly two owners $a(S),b(S)$. Here are the incidence facts used below.

* At a point of $S$ in the interior of $K$, move slightly toward the barycentre of $S$. The resulting point is still interior to $K$ and in the relative interior of $S$. If it were in just one tetrahedron, finiteness and closedness would give a neighbourhood covered by that tetrahedron alone. This contradicts membership in its facet.
* The face intersection property forces the second tetrahedron to contain all of $S$. Two full tetrahedra sharing this triangle on the same side would have intersecting interiors. This bounds the number of owners by two.
* A noncollinear intersection of distinct tetrahedra is a common triangle. Near a relative interior point of that triangle the two tetrahedra occupy opposite sides of its plane. Their union contains a neighbourhood there, so the triangle belongs to $\mathcal P$.

See [ToppOwners](core/formal/ToppOwners.lean) and [InsideFaces](lean/InsideFaces.lean).

## 2. A finite linear system

For a function $u$ on segments, write $Du$ for the sum of the values on the three sides of a triangle. The code allows functions on arbitrary point sets and evaluates them on the required segments. [ToppRim](core/formal/ToppRim.lean) shows that the triangle sum is independent of vertex order. Its sum over all four facets of a tetrahedron vanishes since each edge occurs twice.

Let $u_0$ be one on original boundary edges and zero elsewhere. The temporary diagonal of each quadrilateral is distinct from every original edge. Each exterior triangle therefore has values $1,1,0$. Let $w$ be the restriction of $Du_0$ to $\mathcal P$. For each cell $i$,

$$
\sum_{S\in\mathcal P:\ i\in\{a(S),b(S)\}} w(S)=0.
$$

[FaceSums](lean/FaceSums.lean) establishes this identity with each geometric facet counted once.

Write $Rv$ for $v$ with all values on subsets of the frontier set to zero. Define $Av$ to be the restriction of $D(Rv)$ to $\mathcal P$. We seek $Av=w$. Then $u=u_0+Rv$ agrees with $u_0$ on the boundary and has zero sum on every triangle.

By [finite-dimensional separation](lean/FaceDuality.lean), it suffices to show that every $z$ annihilating the image of $A$ also annihilates $w$. Indeed, if $w$ is outside the image we can extend a linear functional vanishing on the image and taking value one at $w$ to the target space. Its coordinate values give a separating $z$.

We will show that every such $z$ has a potential on tetrahedra,

$$
z(S)=l_{b(S)}-l_{a(S)}.
$$

Pairing with $w$ and grouping terms by tetrahedron then gives zero by the preceding sum identity. [PanelAlgebra](lean/PanelAlgebra.lean) implements this reduction.

## 3. The local obstruction away from vertices

Put $I_x=\{i:x\in C_i\}$. At a point $x$ seek numbers $l_x(i)$ on the incident tetrahedra satisfying

$$
l_x(b(S))-l_x(a(S))=z(S)\qquad (S\in\mathcal P,\ x\in S).
$$

We first prove solvability and uniqueness up to one constant outside a finite set $V$. Take $V$ to include every tetrahedral vertex and every exception to the local visibility property `LocalKernel`. The baseline proves that the latter exceptions lie among the finitely many original boundary vertices.

**Uniqueness.** The tetrahedra in $I_x$ communicate across their triangular contacts through $x$. To see this, exclude all nonincident cells by shrinking a neighbourhood of $x$. A partition into two nonempty classes with no such contact across the partition would put the intersection of the two unions in finitely many lines. Take interior points on the two sides near $x$ off those lines. Local visibility gives an open set of possible common intermediate points. For each chosen endpoint and each line, exclude their affine span. A remaining intermediate point joins the endpoints by two segments avoiding the lines, contradicting separation. The difference of two solutions is therefore constant on $I_x$. See [IncidentCells](lean/IncidentCells.lean).

**Existence.** Applying linear separation to the local system reduces the question to vectors $y$ supported on triangles through $x$ with zero incident sum at each cell. We must show $\sum_S y(S)z(S)=0$. Extend $y$ by zero on exterior triangles.

If $y$ is nonzero, a cell incident to an active triangle must have a second active triangle. At most two tetrahedral facets contain $x$, since $x$ is not a vertex. It follows that $x$ lies in the relative interior of a tetrahedral edge. In every incident cell with an active triangle, all facets through $x$ are active. The communication argument propagates this property to all incident cells. No exterior triangle through $x$ can then exist. Completeness of the boundary implies $x\in\operatorname{int}K$. Thus $y(S)$ is the indicator of $x\in S$ on $\mathcal P$.

Consider $v_x(E)=\mathbf 1_{x\in E}$. Since $x$ is interior, $Rv_x=v_x$. Each triangle through $x$ has exactly one edge through it. In fact, extremality of the contact transfers both endpoints of the edge found above to the triangle, where they remain vertices. It follows that $Av_x=y$, so the annihilator hypothesis gives the required zero pairing. This argument requires no preassigned cyclic ordering around an edge. See [ToppPoint](core/formal/ToppPoint.lean) and [PanelCycle](lean/PanelCycle.lean).

## 4. Integrating local increments

Here is the topological step used twice below. For a function $d(x,y)$, a primitive on a set is a function $f$ such that for every $x$ and all sufficiently close $y$ in that set, $f(y)-f(x)=d(x,y)$. The functions need not be continuous. Two primitives differ locally by a constant and hence by one constant on a connected set.

Suppose every point has an open neighbourhood with a primitive. Pull the increments back along a path. Subdivide its parameter interval into finitely many pieces each lying in the domain of a primitive. Adjust additive constants at successive endpoints. The final difference $J$ is independent of choices. A sufficiently fine rectangular subdivision of a homotopy square similarly gives a primitive first on each strip and then on the square. The common segments are connected, allowing the same adjustment. For a homotopy fixing endpoints, the increments on the two fixed sides vanish. The two paths thus have equal $J$. Concatenating paths adds $J$.

In a simply connected space choose a path to every point from a fixed basepoint and let $F$ be its value of $J$. Mathlib's `SimplyConnectedSpace.paths_homotopic` implies that $F(y)-F(x)$ equals $J$ along any path from $x$ to $y$. On a convex subset having a primitive, use a line segment to conclude that $F$ has the same differences there. See [ToppFlat](core/formal/ToppFlat.lean) and [ToppPath](core/formal/ToppPath.lean).

In particular, suppose a finite closed convex cover of $K$ carries functions $p_i$ whose differences agree on overlaps. For each $x$ the complement $N_x$ of the union of all nonincident cells is open. For $y\in N_x\cap K$ we have $I_y\subseteq I_x$. Define

$$
d(x,y)=p_i(y)-p_i(x)\qquad(i\in I_y).
$$

The value is independent of $i$. For three nested incident sets, one common cell computes all three differences. Thus $d(x,\cdot)$ is a primitive on $N_x\cap K$. Each $p_i$ is also a primitive on its cell. Integration on the whole of $K$ supplies a single function with all the prescribed differences. This is [ToppPrimal](core/formal/ToppPrimal.lean).

## 5. Filling exceptional points and finding the dual potential

Outside $V$ choose local solutions $l_x$. For $y\in N_x\cap(K\setminus V)$ use

$$
d(x,y)=l_y(i)-l_x(i)\qquad(i\in I_y).
$$

Restriction and local uniqueness make this independent of $i$. Nested incident sets again give local primitives. On $C_i\setminus V$ the function $x\mapsto l_x(i)$ is a primitive.

For each $v\in V\cap K$, use the manifold chart and avoid all other exceptional points. In the chart it suffices to obtain a primitive on a punctured ball intersected with the closed half-space. Split this neighbourhood across the first coordinate plane through the puncture. Each punctured half is star-shaped about a point strictly on its side. On small convex neighbourhoods away from the puncture, integration gives a primitive on each half. Their common punctured section is connected. Indeed, cut it in the second coordinate direction. The two resulting star-shaped pieces meet above the puncture along the third coordinate. Adjust one additive constant and glue. This proves the claim at both interior and boundary chart points. See [ToppHalf](core/formal/ToppHalf.lean) and [ToppChart](core/formal/ToppChart.lean).

Pull back the primitive $g$ to a punctured neighbourhood of $v$. In a sufficiently small ball, each incident cell with $v$ removed remains connected. Two points in it can be joined through an interior point avoiding the two forbidden lines through $v$. Hence $l_y(i)-g(y)$ is constant there. Define $l_v(i)$ by that constant. For a common triangle through $v$, choose the same nearby nonexceptional point on the triangle for both cells. The terms involving $g$ cancel, giving the required local equation at $v$.

Now put $p_i(x)=l_x(i)$ on every cell. On $C_i\cap C_j$ the difference $p_i-p_j$ is locally constant. Near $x$ choose a neighbourhood in $N_x$ avoiding $V\setminus\{x\}$. At every other point there, local uniqueness compares the restricted solution at $x$ with the chosen one at that point. This works even when uniqueness at $x$ itself is unknown. Convexity makes the difference constant on the overlap. Apply Section 4 to get $F$. Set $l_i=p_i(x)-F(x)$ for any $x\in C_i$. Evaluating at a common point gives exactly the dual potential of Section 2.

[ToppDual](core/formal/ToppDual.lean) proves the general step. [PanelCycle](lean/PanelCycle.lean) establishes its hypotheses and [CloseTrace](lean/CloseTrace.lean) solves the extension problem. The argument uses simple connectivity of $K$ without assuming simple connectivity of $K\setminus V$.

## 6. Colouring the boundary and counting edges

For distinct vertices write $\omega(x,y)=u([x,y])$ and put $\omega(x,x)=0$. The zero triangle sums give $\omega(a,y)-\omega(a,x)=\omega(x,y)$ for any three vertices in one tetrahedron. Symmetry covers repeated vertices.

At every $x$ choose a vertex $\sigma(x)$ common to all incident cells, fixing $x$ when it is itself a vertex. Such a choice exists because the intersection of all incident cells is a nonempty face of each. Any vertex of this face is a vertex of every incident cell. Choose a vertex $a_i$ of each tetrahedron and put $p_i(x)=\omega(a_i,\sigma(x))$. For $x,y\in C_i$ we have

$$
p_i(y)-p_i(x)=\omega(\sigma(x),\sigma(y)).
$$

This expression is independent of $i$. Applying Section 4 again yields a global function $c$ with the prescribed differences on all tetrahedral edges. Each original edge occurs in a boundary triangle and carries value one, so its endpoints have opposite colours. See [TetPotential](lean/TetPotential.lean), [ToppTrace](core/formal/ToppTrace.lean) and [CloseTrace](lean/CloseTrace.lean).

Finally let $E$ be any finite subset of original edges and $W$ the set of boundary vertices coloured one. Each edge is now represented by the unordered pair of endpoints. Counting incidences over the natural numbers gives

$$
|E|=\sum_{x\in W}\deg_E(x).
$$

If every degree is even, so is $|E|$. [EvenBoundary](lean/EvenBoundary.lean) covers the empty set, branching, disconnected subgraphs and edges on multiple boundary components at once. No decomposition into simple cycles or comparison between chain theories is needed.

[TOPP27](lean/TOPP27.lean) specializes this result to the bounding cycles in the criterion. Applying `exists_iff` gives the equivalence with the total face count. Applying `simultaneous` and [the expanded baseline statement](lean/CheckScope.lean) yields the rationality and comparison bound for one mesh, with the quantifier over triangulations inside the existential quantifier for the mesh.
