# Excluding thirteen cells by a finite necessary-condition test

**Scope.** The [elementary bound](Lower.md) excludes every smaller
mesh. The program [thirteen.py](thirteen.py) excludes exactly thirteen
cells on the same input, giving the stronger computer-assisted lower
bound **14**. No attainment is claimed. This supplement depends on
inspection of a short finite search. It is not a Lean proof.

Run Python 3 with the standard library, keeping lower.py beside
thirteen.py. The latter imports the exact integer coordinates from
the former. The checks make no restriction on the coordinates,
numbering or arithmetic type of the unknown interior vertices.

## 1. Individual cells

Project a cell to its eight vertex labels, leaving each interior
vertex unspecified. The known labels retain their original numbers
0 through 11. Use a positive VTK order. By the global two-coloring,
one can arrange that positions 0, 2, 5, 7 have the color of $B_0$.
Indeed a proper quarter-turn of a cube exchanges the color classes.

Choose the two subsets of known labels independently, at most four
per color. On the first four slots one may use just sorted order
with unknowns last, or the same sequence with its last two entries
interchanged. The rotational group preserving this color realizes
the twelve even permutations of those slots. The opposite positions
are then determined. Both parities of the initial ordering are thus
covered. The program checks these rotations on all six oriented faces.
On the second color it tries all permutations.

The local filters impose only necessary conditions.

* Any diagonal of an original face forces the entire face. The boundary
  classification in Section 2 of Lower.md restricts a multiple owner
  to the two sides across one waist edge, with six known vertices.
* Two original neighbors in one cell cannot occupy opposite corners
  of its body. All forced boundary faces must occur with their given
  outward orders.
* Three known vertices on a cell face determine its plane. In the
  cyclic order induced by that face every other known vertex off
  the face must be strictly on the inner side. Four known vertices
  of one face must be coplanar.

The signature is the sorted multiset of the six cyclic face words,
with an identical marker for all unknowns. The program verifies
that each such signature has a unique representative up to the
twelve rotations above. It finds 349 signatures.

## 2. From individual cells to multisets

Here index $i$ denotes the waist edge joining $i-1$ to $i$. Choose
$k$ paired edges with $0\le k\le3$. Section 3 of Lower.md excludes
four. The ownership groups fix the $10-k$ boundary cells. For every
junction add one of the possible interior cells containing all three
vertices of that column, as required of $D_i$ in Section 2. They
are distinct. Every column touched by a paired edge already has two
cells on $F_i$. No remaining cell may contain all three column vertices.
A cap cannot contain the opposite-level vertex at that column either.
At a junction both cap vertices must occur among the remaining
interior cells by the odd link counts of Section 4.

At most four cells remain after these choices. Fill their slots by
multisets of interior-cell signatures. To avoid a large Cartesian
product, split this multiset into two sorted lists of length at most
two. Keep exactly the splits that balance the projected face words,
apart from possible arithmetic collisions that could only retain
additional candidates. Each nonboundary word must match a reversed
word. For a word equal to its reversal the multiplicity is even.
For every other pair, subtract the reverse multiplicity and pack these
signed differences in an integer with weights $256^j$. Multiplicities
are bounded by 78 face occurrences, so a nonzero highest coefficient
cannot be canceled by the sum of the lower positions. No machine
integer overflow occurs in Python.

The next necessary tests concern each pair of cells. Their common
known vertices must lie in their intersection, a single proper face
of each. If they share two known vertices, those vertices have the
same cube-graph distance in the two cells, either one or two. A shared
diagonal or three or more common vertices force facet contact.
A common facet must have opposite projected words containing all
shared known vertices. For each cell, every subset of its interior
facets must have at least that many potential neighboring cells,
since two different cells cannot share two facets.

The remaining multiset counts for $k=0,1,2,3$ are respectively
$1,4,0,36$.

## 3. Eliminating the 41 multisets

* In one pattern the three interior cells have no known vertices.
  At most three contacts occur among them, leaving at least
  $18-2\cdot3=12$ facets facing the boundary cells. Only the ten
  opposite inner quadrilaterals of the boundary cells are available.
* In 28 patterns there are three paired edges and every corresponding
  cap edge belongs to exactly two cells. As at the end of Section 4
  of Lower.md, their common side faces force all four column
  correspondences on both caps. This supplies every step of the
  impossible cyclic recurrence.
* The remaining 12 multisets fail the partial-identification search
  below, with 504 recursion nodes in total in the supplied order.

At the start of that search every unknown slot has a distinct temporary
label. Unmatched facets are exactly those not on the original boundary.
Pick an unmatched facet, try every unmatched facet of a different cell
in reversed order and all four cyclic shifts, then identify the four
corresponding pairs and delete both facets from the unmatched set.
The implementation chooses a facet with few available matches. It
never identifies two known labels or a known and an unknown label.
An identification that would merge two slots of one cell is rejected.

All labels already shared by a prospective pair of neighbors must
lie on both proposed matching facets. At each step common labels
of two cells must fit on a single facet in each, even if the final
intersection will only be an edge or vertex. Two common labels
must describe an edge in both cells or in neither. These tests
are valid for partial identifications because distinct slots of
one cell must remain distinct, so such an obstruction cannot
disappear when other labels are identified.

In any genuine mesh, the actual neighbor of the chosen facet and
its actual reversed cyclic shift would occur in this enumeration.
The forced identifications would preserve every stated test.
Induction over the remaining interior facets would therefore reach
an empty unmatched set. The search reaches none. It does not need
to infer all vertex identifications from face pairings or to solve
any nonlinear coordinate equations.

## 4. Relative openness

The program repeats the local classification with the opposite-vertex
sign test relaxed from strictly negative to nonpositive, and checks
that the signature dictionary is unchanged. This is enough to transfer
the finite exclusion to some relatively open neighborhood among the
labeled realizations of Section 7 of Lower.md. All omitted placements
are excluded by purely combinatorial tests, or by a strictly positive
determinant where strict negativity is necessary, or by a nonzero
determinant where planarity is necessary. These finitely many strict
obstructions persist. Allowing zero determinants in the relaxed
off-facet test protects the argument against a formerly zero sign
becoming favorable. The later stages use only discrete incidences
and the stable cyclic obstruction. Thus the bound 14 holds locally
as well, without a specified radius.
