# Guaranteed savings from a spanning forest

Fix a spherical face-to-face quadrangulation by $2m$ strictly convex quadrilaterals and any perfect matching of adjacent faces. Use the labels and triangle weights of [Relay.md](Relay.md). In one colouring the paired faces are $ABCD,ABEF$ with $A,C,E$ black. A pair gives one edge $CE$ of the black multigraph and the three singleton arrows

$$
 AD\to AF,\qquad CD\to EF,\qquad CB\to EB.
$$

An arrow relates two positive singleton weights by the factor from the corresponding row of the table in Relay. The first arrow keeps the black endpoint fixed. The other two project to the **same labelled edge** $CE$ of the black graph. All six corners of a pair are distinct by the face-to-face condition. In particular these last two arrows have disjoint endpoint sets in the singleton graph. Parallel graph edges always retain separate labels.

## The two forest ranks

Take a spanning forest in each colouring's black graph, ignoring isolated vertices. Write $a,b$ for the numbers of incident vertices in these graphs and $r_0,r_1$ for their forest sizes in edges. A component on $v\ge2$ vertices contributes $v-1\ge v/2$ forest edges. Hence $2(r_0+r_1)\ge a+b$.

Call an original vertex active if it occurs in one of the two graphs. The active vertices of a matched pair contributed by that pair are exactly the four corners outside its matched edge. Thus a vertex is inactive precisely when every incident face is matched along an edge containing it. The sphere has $2m+2$ vertices and $4m$ edges. Each vertex has degree at least three, since at a degree-two vertex the same two faces would share two edges. The sum of $4-\deg v$ over all vertices is eight, so at least eight vertices have degree three.

Let $i$ be the number of inactive vertices and let $L$ count the incidences of matched edges with active endpoints. Each inactive vertex has even degree and uses at least two matched edges. Thus $2i+L\le2m$.

Every degree-three vertex is active. If it is incident to a matched edge, charge it to its incidence there. Otherwise look at its three neighbours in cyclic order. In each incident quadrilateral exactly one of the two neighbouring corners belongs to that face's matched edge. Some neighbour $u$ must have different statuses in the two faces on the corresponding spoke. Otherwise the three neighbours could be labelled alternately around a three-cycle. This $u$ is active by the face that omits it, and is an endpoint of the matched edge in the other face. Charge the degree-three vertex to this latter incidence at $u$.

Each counted incidence accepts at most three charges. One can come from the endpoint itself. In either of the two faces on the matched edge, only the neighbour along the other edge at that endpoint can send a charge. Thus $8\le3L$, and integrality gives $L\ge3$ and $i\le m-2$. The two active sets are disjoint, so

$$
 a+b=2m+2-i\ge m+4,\qquad 4\max(r_0,r_1)\ge m+4 .
$$

## Reserving both arrows of every nonforest edge

For one colouring let $r$ be its forest size. Propagate the black weights along the forest. Reserve the last two singleton arrows of **every** nonforest edge for possible repairs, even if the black equation happens to hold there. Delete these arrows before propagating singleton weights. This reserves at most $344(m-r)$ extra cells.

Before deletion every singleton vertex has degree two, since an unpaired boundary edge is incident to two faces. After deletion every component is a path, an isolated vertex or a cycle of length at least two. **Each surviving cycle contains at least two first-row arrows.** To see this, project its vertices to their black endpoints and suppress the stationary first-row steps. If the resulting walk is empty, the conclusion follows from the original cycle length. Otherwise it is a closed walk in the forest. The subtree of edges it traverses has at least two distinct leaves. At each leaf the walk must reverse along the very same forest edge. The original cycle uses distinct arrows, and the two moving arrows of this forest edge have disjoint endpoints. They cannot be consecutive in the original cycle. At least one stationary step separates them at each leaf. The two leaves require distinct stationary steps.

Omit one first-row arrow per surviving cycle and solve the remaining path equations by multiplication and division, starting with weight one on each component. At most $m/2$ arrows are omitted, for at most $37m$ additional cells at 74 per correction. Every forest pair now satisfies both black and singleton conditions in its last two rows. A first-row defect is corrected in an end pyramid, leaving those rows unchanged. Hence **at least $r$ pairs** qualify for the [axial filling](Axis.md) or for direct omission when $\rho=1$.

## Cell count

The two [compressed end pyramids](Weld.md) cost $328$ together. In a compatible pair the [axial filling](Axis.md) and two bridge operations cost $462$ in all. A pair with a mismatch in either of the last two rows uses at most $634$ before the later corrections, because the two sectors meeting at $ROS$ save 44 by sharing a pole. The options when $\rho=1$ cost less. Each of the last two corrections costs 172. It is safe to reserve both for each nonforest edge. Counting the first-row charges separately gives

$$
 H_{\rm loc}\le(328+462)r+(328+634+344)(m-r)+37m
   =1343m-516r .
$$

Using the larger rank or taking the cheaper realized count over the two colourings yields

$$ H_{\rm loc}+516\le1214m . $$

All comparisons use the same matching. The choices are independent across stars because their prescribed quadrilaterals remain whole. With $M$ pairs over $T$ stars, the estimate $2M+5F\le54T$ of [General.md](General.md) gives $H+3035F\le32262T$. The additional [unit-weight comparison](Pure.md) improves the worst-case coefficient further.
