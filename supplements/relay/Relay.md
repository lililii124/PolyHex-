# Local repairs for prescribed quadrilateral boundary meshes

**Proposed bound.** Under the two hypotheses in [General.md](General.md), take any relative straight triangulation with $T$ tetrahedra and one diagonal per input quadrilateral. For $F$ prescribed faces, the following construction gives

$$
             2 H + 7595 F \le 81854 T .
$$

In particular the same bound applies to $T_*$ when either diagonal may be chosen. The mesh consists of convex cube-type hexahedra with planar faces and preserves the entire prescribed complex. For rational input the construction permits rational coordinates. This is a proof for review. [Lean](PrismCounts.lean) checks the counting inequalities under their displayed hypotheses. The geometric operations, the graph interpretation and the passage from an embedded solid to the counting hypotheses are mathematical arguments outside that file.

## 1. Two pyramids

Use the matching, notation, reflection formula and weighted triangle patches of [Prism.md, Sections 1–4](Prism.md). In this section the letter $F$ at a corner means a vertex. A pair of faces is $ABCD,ABEF$ with $A,C,E$ black. Write

$$ A+cC=bB+dD,\qquad A+c'E=b'B+d'F,\qquad
 \rho=b'/b,\quad \sigma=d'/d,\quad \tau=c'/c $$

in homogeneous lifts. Assign a positive weight $K_X$ to every black radial endpoint and a positive singleton weight $h_{XY}$ to each unpaired edge from black $X$ to white $Y$. The triangle $OXY$ over this edge uses the five-quad short patch. Its split edge $OX$ has weights $(1,K_X)$, its singleton $Y$ has weight $h_{XY}$. It is the same patch in both incident pairs. Only the black radial edges are split. All split points on a given radial edge coincide.

Retain the left end pyramid at $O$. Start with the right pyramid at the interior point $S$ of the right cone as in Prism. Section 4 below allows $S=O$ if no intervening tetrahedron is required. On each side of a pair use the same four end blocks as in Prism, with the exposed mixed patches shortened. Their counts are $54,68,66,64$ from upper skin sizes $12,16,15,15$ and mirror rim lengths $6,4,6,4$. The endpoints at $O$ or $S$ always have weight one. The three external triangle data of the two ends are as follows, before local correction.

| Left edge | Black weight | Singleton weight | Right edge | Black weight | Singleton weight |
|---|---:|---:|---|---:|---:|
| $AD$ | $K_A$ | $h_{AD}$ | $AF$ | $K_A$ | $\sigma h_{AD}$ |
| $CD$ | $K_C$ | $h_{CD}$ | $EF$ | $\tau K_C$ | $\sigma h_{CD}$ |
| $CB$ | $K_C$ | $h_{CB}$ | $EB$ | $\tau K_C$ | $\rho h_{CB}$ |

For clarity, use the long fixed patches on $ADX,BCY,ODX$ with singleton one and the two weighted lifts at the exchanged endpoints. On $OCY$ use the two short halves with singleton the split point of $CY$ of weight one, and weights $(1,K_C)$ on $OC$. The half at $OY$ follows by reflection. On the other end use the primed data and $\tau K_C$. This convention also covers a black weight other than one.

The opening on $ABO$ consists of $ABYX$ and three short patches. Their singleton weights at $X,X,B$ are $h_{AD} w_X/d,h_{CD} w_X/d,h_{CB}$. The other endpoint weights on $OA,OY,OY$ are respectively $K_A,K_C w_Y/c,K_C w_Y/c$. These follow from the reflection multipliers of the end pieces. Transport by the lift map $A\mapsto A,B\mapsto \rho B,O\mapsto S$. In particular $X_*=2A+bB+O$ goes to $2A+b'B+S$ and $Y_*=A+2bB+O$ goes to $A+2b'B+S$. Transport multiplies the normalized weights of $X,Y,B$ by $w'_X/w_X,w'_Y/w_Y,\rho$. Substitution in the table gives exactly the second opening. Each opening is a 16-quad disk splitting only the $OA$ or $SA$ edge of the triangular outline.

## 2. The central tetrahedron

For $S\ne O$ let $M=(O+S)/2$. Prescribe the following common side traces.

* On $OSA$ put short patches on $OMA,SMA$ with singleton $M$ of weight one and split edges $OA,SA$ with weights $(1,K_A)$.
* On $OSB$ put short patches on $OMB,SMB$, splitting $BM$ with weights $(1,2)$ and giving singleton $O$ or $S$ weight one. In particular the line $BM$ contributes two mirror edges. The split on $OS$ is at $M$.

If $\rho=1$, reflection interchanging $O,S$ and fixing $A,B$ on $ABOS$ transports the two openings. The upper skin has $16+5+5$ quadrilaterals and the mirror rim has $1+1+2$ edges. This uses 108 cells.

Otherwise cone $ABOS$ from its centroid $R$. The following four tetrahedra transfer the opening and match all internal faces.

| Tetrahedron | Operation | Cells |
|---|---|---:|
| $ABOR$ | [Separating disk](Saddle.md) in the order $I,J,U,V=A,O,B,R$ | $102+80$ |
| $AROS$ | Exchange $O,S$ | $108$ |
| $ABRS$ | Exchange $R,B$ with multiplier $\rho$ from $R$ to $B$ | $110$ |
| $RBOS$ | Exchange $O,S$ | $86$ |

In the first row the disk's first half carries the opening on $ABO$ and transports it to $ARO$ by exchanging $B,R$. Its other half carries the long patch on $ARB$ splitting $RB$ with weights $(1,\rho)$ and singleton one, transported to $ORB$ by exchanging $A,O$. The proof of [Saddle.md](Saddle.md) allows the entire opening on the first half. The upper exterior patch has the same boundary as a short patch with the given split on $AO$. Every constituent quadrilateral lies on the original supporting plane, and the other two triangle sides remain unsplit. All disk supports, rim counts and cancellations therefore still apply. The two upper counts are $16+8$ and $10+8$ with rims 6 and 8.

The next two rows successively transport the opening from $ARO$ to $ARS$ and $ABS$, giving the required lift map. Use the same long trace on $SRB$ as on $ORB$. On $ROS$ use the long patch with split $OS$ and unit weights. These traces together with $OSA,OSB$ specify every other face. In the second and third rows the upper counts are both 26 with rims 4 and 6. The last has upper count 20 and rim 6. This costs 486 cells in all.

## 3. Correcting mismatches

Write $OSXY$ for each remaining tetrahedron, with $XY$ in $AF,EF,EB$. This use of $X,Y$ is local. On $OXY$ the pair of weights is $(k_o,h_o)=(K_X,h_{XY})$. On $SXY$ use the pair $(k_s,h_s)$ from the right side of the table. On $OSX$ use the same trace as on $OSA$ with weights $k_o,k_s$ on the respective halves. On $OSY$ use the same trace as on $OSB$. Both occurrences of $OSE$ use the same pair of black weights, and the two occurrences of $OSF$ agree as well.

When both weight pairs agree, exchanging $O,S$ fills the tetrahedron with $4(5+5+5)+4=64$ cells. Otherwise split it into $OXMY$ and $SXMY$. For $P=O,S$ the tetrahedron $PXMY$ uses the [118-cell construction](Saddle.md) with opposite split edges $PX,MY$. Their weights are $(1,k_p),(2,1)$. Over $PX$ the two singletons $M,Y$ have weights $1,h_p$, and over $MY$ both singletons $P,X$ have weight one. Thus the two traces on $XMY$ coincide regardless of both mismatches. This costs $236-64=172$ extra cells.

The first row $AF$ always has equal black weights. Correct its singleton mismatch at the right end instead. In that pyramid let $X'$ denote the primed opening point $X$. Replace only the 66-cell tetrahedron $SAFX'$ by the separating disk construction with split edges $SA,FX'$ of weights $(1,K_A),(d',w'_X)$. Use short patches over $SA$ with independent singletons $F,X'$ of weights $h_{AF},h_{AD}w'_X/d$. Use long patches over $FX'$ with singletons $S,A$ both of weight one. This fixes $SAF$, preserves the opening on $SAX'$ and keeps the two other faces unchanged. The cost is $138-66=72$. The first remaining tetrahedron can now use 64 cells.

## 4. Omission and cost

If $\rho=1$ and the last two rows match both weights, take $S=O$ from the start. The prescribed triangles are then exactly the exterior of the two end pyramids after any first-row repair, and the openings coincide on the common triangle by Section 1. Omit the entire central tetrahedron and the three remaining tetrahedra. No degenerate block is generated. The cost is 504 plus any first-row repair.

In every case the basic allowance per pair is

$$ 2(54+68+66+64)+486+3(64)=1182 $$

plus at most $72,172,172$ for the three respective rows. All local divisions either split a convex region by coning or use the separating disk with the stated supports. The patch on every internal triangle has the same physical points on both sides, even where frames differ. External edges stay intact. Opposite facet cycles cancel as in [Prism.md, Section 7](Prism.md). The ray count and local path argument there give coverage and full closed-face intersections, including lower-dimensional contacts. Rational choices remain rational because all weight propagation, coning, chart changes and mirror intersections use field operations with nonzero denominators.

## 5. Which equations to retain

On one sphere with $2m$ faces and a fixed matching, first consider the graph on black vertices with one directed edge $C\to E$ of factor $\tau$ per pair. Set one root weight to one per component. Propagate $K_E=\tau K_C$ along a spanning forest, using reciprocal factors when walking backwards. This assigns all involved vertices. Give other black vertices weight one. If $d$ equations fail, pay $344d$ for the last two rows of their pairs and remove those rows from the following graph. This pays for both the radial and the singleton corrections in the affected rows.

The graph of singleton equations has one vertex per unpaired original edge. The three arrows per pair are

$$ AD\to AF,\qquad CD\to EF,\qquad CB\to EB $$

with factors $\sigma,\sigma,\rho$. An arrow $u\to v$ with factor $r$ asks for $h_v=r h_u$. Each vertex has degree two before removal because its edge occurs on exactly two prescribed faces and once per incident face. There is no loop. The faces of a matched pair share exactly their one common edge and its endpoints. Parallel arrows are permitted. After removal, components are paths, isolated vertices or cycles of length at least two.

Assign cost 72 to the first arrow in each pair and 172 to each other arrow. Retain paths. In each cycle omit one cheapest arrow. Equivalently insert the 172-cost edges first and then the 72-cost edges, accepting an edge only when it connects distinct components. Propagate positive weights on the resulting forest. Every retained equation holds. An omitted equation may still hold, in which case there is no repair. Otherwise pay the corresponding cost. The cheapest edge of a cycle costs at most half its total. Thus the residual charge is bounded by $(416m-344d)/2$. Altogether

$$
 H\le1182m+344d+\tfrac12(416m-344d)
 =1390m+172d\le1562m.
$$

This argument uses no assumption that the products of arbitrary prescribed ratios close around cycles. [relay.py](relay.py) checks the degree conditions and the charge inequality during scheduling.

## 6. Using both colourings

The matching is unchanged when colours are exchanged. Write $a,b$ for the numbers of vertices occurring in the two respective black graphs, and $d,e$ for their respective numbers of failed equations. There are no loops. A tree on $v\ge2$ vertices retains $v-1\ge v/2$ equations. Thus $a+2d\le 2m$ and $b+2e\le2m$.

There are $2m+2$ vertices by Euler's formula for the quadrangulated sphere. A vertex absent from both graphs must occur at a matched-edge endpoint in **every** incident face. Indeed the four other vertices of each pair occur as $C,E$ in one colouring and the corresponding two in the other. Each such absent vertex has valence at least three, since a valence-two vertex would have the same two incident faces on both of its incident edges, violating face-to-face incidence. The incident faces are paired at the vertex. Its valence is therefore even and at least four. Each absent vertex consumes at least two of the $2m$ matched-edge endpoints counted with multiplicity. Hence there are at most $m$ absent vertices and $a+b\ge m+2$. Consequently $d+e\le(3m-2)/2$. Taking the cheaper colouring gives

$$ H\le 1390m+86(d+e)\le 1519m-86 . $$

A local colouring affects no external quadrilateral, so this choice is independent on different stars. In the [general construction](General.md), select the cheaper of the two complementary schedules by total local boundary size. With $T$ stars and $M$ pairs in all, $2M+5F\le54T$. Summing the preceding estimate yields

$$
 2H\le3038M-172T\le81854T-7595F .
$$

The argument holds for any adjacent perfect matching per star. The executable uses the first such matching per general parent. On standalone stars of at most twelve faces it also explores every adjacent perfect matching. [PrismCounts.lean](PrismCounts.lean) proves the numerical bounds for paths and cycles, one colouring, two colourings and the final budget given the displayed combinatorial data. None of these statements asserts the geometric realization in Lean.

## 7. A sharp count for the fixed template family on one input

Define the family precisely by the matched pairs of Section 1, the specified end blocks and openings, the central block menu of Section 2 and the two repair rules and omission of Sections 3–4. All positive real weights, both colourings and every adjacent matching are allowed. Within this family the minimum for [warped.json](warped.json) is **5,982**.

[family.py](family.py) reads only the twelve coordinates and ten loops. It selects five of the twenty boundary edges and keeps each selection covering all ten faces once. It solves the homogeneous face relations by projected area determinants, checks all coordinates and tests both colourings. For each of the resulting forty cases, every $\rho$ differs from one, and at least one singleton cycle has multiplier product different from one. The [witnesses](family.json) list all five ratios and a signed cycle for every case. Number the rows one through fifteen in matching order as in Section 1, with negative indices denoting reversed arrows. The short patch determines its positive weights up to common scale. The split point fixes the endpoint ratio. In the outer cycle, the singleton has only one interior neighbor. Its barycentric ratio is $(4h:1:K)$ after normalization at the apex, so it determines the singleton weight as well. Thus different normalized weights cannot silently give identical geometric traces. Interchanging the two faces of a pair reverses its arrows and inverts their factors, preserving both obstructions. The cycle products are necessary by multiplication of positive real equations.

It follows that five full bridges and at least one repair are mandatory. A black mismatch itself incurs repairs. If there is no black mismatch, the displayed singleton cycle forces a repair. The lower count is therefore $5(1182)+72=5982$. The [chosen instance](best.json) attains this with one first-row repair. The [streaming verification](best-report.json) checks the actual coordinates. This restricted argument says nothing about the minimum when other templates or subdivisions are allowed. The separate [unrestricted lower-bound search](Thirteen.md) addresses a different question.
