# Local weight equations

[Weights.lean](Weights.lean) checks the weight assignments in Section 8
using the exchange equation of Section 7. It imports only `Std` and is
independent of the other Lean modules.

## Arithmetic and data

`Arithmetic W` takes a type of admissible weights, a unit, multiplication
and division. Multiplication is commutative, associative and cancellative,
with the given left unit. Division satisfies \((x/y)y=x\). These laws are
explicit parameters to the theorems. In the intended interpretation,
\(W\) consists of strictly positive reals or strictly positive rationals,
so the operations stay in the carrier. The module does not build either
number system or use an order relation.

For a zero edge with endpoint weights \(w=(w_0,w_1)\), let
\(h=(h_0,h_1)\) be the singleton weights at those vertices on the faces
containing the opposite zero edge. Then `Exchange R w h` means
\(h_0/w_0=h_1/w_1\). The proof of `exchange_of_cross` derives this equality
from \(h_0 w_1=h_1 w_0\) by multiplication and cancellation. Two choices
used below are \(h=w\) and \(h=(w_0/w_1,1)\).

A `Piece` stores both oriented endpoint pairs and all four singleton
weights. The field `overE` is ordered by the endpoints of the opposite
edge \(g\), and `overG` by those of \(e\). The predicate `AllAdmit` checks
the exchange equation in at least one of the two orders for each list
entry. The length counts entries in the explicit list.

## What is proved

| Input | Construction and exchange proof | Boundary and shared weights | Pieces |
| --- | --- | --- | ---: |
| Three vertices of one color | `pieces31`, `complete31` | `trace31` | 3 |
| Two vertices of each color | `plan22`, `pieces22`, `complete22` | `trace22` | 8 |
| All four vertices of one color | `plan40`, `pieces40`, `complete40` | `trace40` | 9 |

* **Three plus one.** The new edge \(BD\) copies the singleton weights on
  the two faces containing \(A_0A_1\). One internal singleton is set to
  the unit. The other two are endpoint ratios on \(A_0A_2\) and
  \(A_1A_2\). The first piece exchanges \(B,D\), while the other two
  exchange \(A_i,A_2\). The trace proof recovers all prescribed weights
  and checks the two occurrences of each internal singleton.
* **Two plus two.** The singleton at \(P\) on \(PB_0B_1\) is the unit.
  Each edge \(PA_i\) copies the weights at \(P,A_i\) opposite
  \(B_0B_1\), allowing two direct exchanges. The four singleton weights
  on \(PA_iB_j\) and three fan weights on \(PA_0A_1\) are arbitrary.
  The trace proof checks how they pass to both remaining three-piece
  constructions. The original tetrahedron need not admit any exchange.
* **Four equal colors.** The three new singleton weights at \(D\) on
  \(DEA,DEB,DEC\) are arbitrary. Each is used twice. The trace proof
  checks these agreements, the six original endpoint pairs, all four
  prescribed fans, and the local traces of the three children.

The proofs apply to the specified incidence patterns. They do not
construct points, establish the geometric subdivision, prove that the
exchange gives a spatial reflection, or verify that the resulting
hexahedra fill the solid.

## Reproduce

From the repository root, run

```sh
lean --version
lean formal/Weights.lean
```

Lean 4.14.0 returned exit code 0. All nine `#print axioms` reports
read `does not depend on any axioms`. The arithmetic hypotheses above
remain explicit parameters of the general statements.
