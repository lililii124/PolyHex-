# Unit weights on monochromatic parents

Use the two complementary schedules of [General.md](General.md). Choose the one with fewer **total local boundary quadrilaterals**. Within each parent try the [forest construction](Rank.md) in both colourings and also the assignment with every radial and singleton weight equal to one. The least expensive realized choice satisfies

$$ H\le 26799 T+607 F . $$

Here $H$ counts final hexahedra, $T$ is the size of the relative triangulation and $F$ is the number of prescribed quadrilaterals. All choices preserve the local boundary. There is no requirement that the original solid have a global vertex colouring.

## Cost for an arbitrary parent

A parent has $2m$ local quadrilaterals. The [joined end blocks](Weld.md) cost $2\cdot164=328$ per pair. A first-row correction adds $238-164=74$. If the second and third rows agree, the [axial filling](Axis.md) brings the remaining cost to $678-216=462$, or zero when $\rho=1$. Otherwise joining the two chambers on $ROS$ removes two five-quad half-patches and four rim edges, saving $4(5+5)+4=44$ cells when the full bridge is needed. The two possible later corrections add at most $2\cdot172$. For $\rho=1$ the shorter bridge is cheaper still. Thus every pair costs at most

$$ 328+74+634+344=1380 . $$

For a black forest of rank $r$, the first-row charge is at most $74m/2$ by the two stationary steps per surviving cycle. Its $r$ forest pairs need neither later correction. Thus

$$ H_{\rm loc}\le(328+462)r+(328+634+344)(m-r)+37m=1343m-516r. $$

Since one colouring has $4r\ge m+4$, this gives $H_{\rm loc}\le1214m-516$.

## Which pairs can have a nontrivial ratio?

A pure parent is one whose original tetrahedron has the $4+0$ label profile in General. It owns no prescribed base, since every original boundary triangle has mixed labels. All its interface triangles are monochromatic. With $d\le6$ marked edges, the parent has $4+2d$ interface triangles. Exactly one triangle on each of its four original faces is eligible for switching. If $t\le4$ are switched, then

$$ 2m=3(4+2d)+3t,\qquad m=6+3d+3t/2 . $$

In particular $t$ is even. For one triangle denote its vertices by $v_i$, its edge midpoints by $M_i=(v_i+v_{i+1})/2$ and its centroid by $g$, using indices modulo three. The [triangle templates](tiles.py) are equivariant under every permutation of the three corners. An unswitched triangle has the three corner quadrilaterals $(v_i,M_i,g,M_{i-1})$. In the switched triangle each such quadrilateral uses $z_i=(2g+M_i+M_{i-1})/4$ in place of $g$. Its other three quadrilaterals are $(M_i,z_{i+1},g,z_i)$, called central quadrilaterals.

Consider a matched pair containing **no switched corner quadrilateral**. Its two faces correspond by an affine map of their planes fixing the common edge pointwise. There are three cases.

* Inside an unswitched triangle the common edge is $M_i g$. Interchanging $v_i,v_{i+1}$ fixes both endpoints and exchanges the incident corner quadrilaterals.
* Inside a switched triangle two central quadrilaterals meet along $z_i g$. Interchanging the two vertices other than $v_i$ fixes both endpoints and exchanges those quadrilaterals. A central quadrilateral has no edge on the triangle outline.
* Across two triangles the common edge is a half-edge from an original triangle corner to the midpoint of a triangle side. Both quadrilaterals must be unswitched corners. The affine map fixing that entire triangle side and sending the third vertex to the other third vertex maps one quadrilateral to the other. The two triangle planes may differ.

In the notation $ABCD,ABEF$ of [Relay.md](Relay.md), this correspondence fixes $A,B$ and sends $C,D$ to $E,F$. It carries the normalized affine relation $A+cC=bB+dD$ to the primed relation with the same coefficients. Uniqueness gives $\rho=\sigma=\tau=1$ in either colouring. Every other matched pair consumes at least one of the $3t$ switched corner quadrilaterals. Thus at most $3t$ pairs can have a nontrivial ratio, independently of which matching is used.

## A deduction valid in either schedule

With unit weights the three rows agree on every pair with all three ratios equal to one. Direct omission gives cost 328 for each such pair. The remaining pairs cost at most 1380 each. Therefore

$$ H_{\rm loc}\le328m+(1380-328)3t=328m+3156t. $$

For $5\le d\le6$ the difference between the forest bound and this bound is

$$
 (1214m-516)-(328m+3156t)
 = 886(6+3d)-516-1827t\ge10782.
$$

The deduction $D(d)=607\max(6d-27,0)$ is at most 5463 in this range and zero for $d\le4$. For a mixed parent take $D=0$. In either schedule the cheaper local choice thus satisfies

$$ H_{\rm loc}\le607(2m)-516-D . $$

The same $D$ works for both schedules, including when they switch different numbers of triangles.

## Global sum

Let $N_0,N_1$ be the sums of local boundary sizes, each including the $F$ prescribed bases once. The selected schedule has size at most $(N_0+N_1)/2$. Before counting the bases, General bounds the average face count of a pure parent by $3(4+2d)+6=18+6d$ and that of either mixed profile by 45. For a pure parent,

$$ 607(18+6d)-D(d)\le607\cdot45 . $$

Consequently $607\min(N_0,N_1)-\sum D\le607(45T+F)$. Subtracting $516T$ gives $(607\cdot45-516)T+607F=26799T+607F$ as claimed. The argument averages boundary counts globally and takes a uniform deduction per parent. It never assumes independent parity choices on opposite sides of a shared interface.

Since an original tetrahedron has at most three boundary triangles, $2F\le 3T$. This yields the uniform bound $2H\le55\,419T$ and hence $H\le27\,709.5T$. All estimates refer to a comparison triangulation in the sense of [General.md](General.md). For rational input the perturbation argument there permits rational output even for comparison with the minimum $T_{\ast}$ over real interior coordinates.

## Reference check

[pure_checks.py](pure_checks.py) enumerates the 64 subsets of marked edges of a reference tetrahedron in a fixed splitting order and the eight even subsets of its four distinguished triangles. Across these 512 shells it compares the normalized affine coefficients on 25,208 adjacent pairs that avoid switched corners. It also checks both numerical deductions on each shell. This finite test uses the reference positions before displacement and generates no volume cells. The affine argument above covers arbitrary valid triangle positions and splitting orders.
