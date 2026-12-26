# Projective synchronization

From the revision root run

```sh
lean --version
lean formal/Projective.lean
```

The module imports only `Init`. Tested with Lean 4.14.0, commit `410fab728470`.
All twelve `#print axioms` reports say `does not depend on any axioms`.

## General statement

Use one index for each corresponding vertex of the shared template. Let
$u_i$ and $v_i$ be reference and actual homogeneous representatives, with
$A u_i=d_i v_i$ and $d_i>0$. The desired weights $w_i$ belong to the
actual geometry. For a positive common factor $c$, set

$$r_i=\frac{c w_i}{d_i}.$$

`pull_positive` proves positivity. `pull_unique` proves uniqueness of
these reference weights when the effective coefficients are specified
by $r_i d_i=c w_i$. It makes no uniqueness claim from agreement of a
single normalized point.

For any finite list of indices and arbitrary template coefficients $b_i$,
`transport` proves the homogeneous identity

$$A\!\left(\sum_i r_i b_i u_i\right)=c\sum_i w_i b_i v_i.$$

The proof uses linearity, the vertex images and scalar cancellation.
It proceeds by induction on the list, so it covers edges, triangles and
templates with any finite number of vertices.

For normalization take the nonempty support of the template point.
The vertex representatives have positive last coordinates and the
coefficients on that support are positive. `weighted_positive` proves
the actual sum has positive last coordinate. `cancel_factor` and
`normalize_scale` prove cancellation in each coordinate ratio, including
signed numerators. `chart_value` allows a further positive rescaling
of the reference sum before applying its linear map.

`synchronized` combines two such identities. The two maps can have
different reference representatives, denominators, common weight factors
and preliminary rescalings. Using the same actual vertices, weights,
template coefficients and index correspondence gives equal normalized
coordinates in every component.

## Exact controls

In `Control`, a tuple stores three integer coordinate numerators and a
positive common denominator. Equality after normalization is tested by
cross multiplication.

| Calculation | Homogeneous tuple | First coordinate |
| --- | --- | --- |
| Equal reference weights with map factors 1 and 2 | (5, 6, 6, 12) | 5/12 |
| Equal weights in the actual geometry | (3, 4, 4, 8) | 3/8 |
| Corrected reference weights 2 and 1 | (6, 8, 8, 16) | 3/8 |

The first two tuples give distinct points. The corrected tuple agrees
with the actual point in all three components. The triangle check also
shows that changing the singleton weight from 1 to 2 preserves the split
of the opposite edge while moving the interior median node from
$(1/2,1/2)$ to $(1/3,1/3)$.

## Scope

The scalar, space, linear map and coordinate laws are explicit hypotheses
of the general theorems. The intended interpretation uses ordinary real
homogeneous coordinates and division by the last component. The module
does not construct the paper's parent maps, prove their geometric
incidences, or instantiate a real vector space in Lean. It assumes the
given vertex images and index correspondence. The concrete controls use
independent integer arithmetic.
