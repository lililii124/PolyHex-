# PolyHex in Lean

Lean 4.14.0 accepts the closed proof
[`PolyHex.Prescribed.prescribed_boundary`](PrescribedBoundary.lean) of
[`PolyHex.Prescribed.TheoremOne`](TheoremOne.lean). There are no additional
premises on this declaration. For an admissible solid and prescribed
quadrangulation, the two conditions are even face count and even length
of every boundary edge cycle that bounds a mod-two chain in the solid.

```lean
import PrescribedBoundary

example : PolyHex.Prescribed.TheoremOne :=
  PolyHex.Prescribed.prescribed_boundary

#print axioms PolyHex.Prescribed.prescribed_boundary
```

The result includes exact boundary preservation, convex cells with planar
facets, rational output for rational input, and a linear size guarantee.
[`construct_joint`](SimultaneousBoundary.lean) gives one mesh satisfying
both the rationality clause and **H ≤ 385568 T** for any supplied
compatible T-tetrahedron triangulation. [BoundaryJoint](BoundaryJoint.lean)
gives the simultaneous version for all comparison triangulations.

## Reviewing the formal statement

Read [the proof guide](STATUS.md) alongside [the manuscript](../paper/statement.tex).
The [equivalent finite-set formulation](BoundaryUnnumbered.lean) uses
unindexed quadrilaterals and cell bodies. [BoundaryFiniteSkin](BoundaryFiniteSkin.lean)
has the planar-facet and intact-boundary results.
[HomologyTheorem](HomologyTheorem.lean) spells out the cycle test in the
first singular homology group over the field of two elements. The
[unit cube](CubePrescribed.lean) exercises the hypotheses using a direct
calculation on its edges.

This is a classical existence proof. Independent assessment of the
translation, the paper and novelty remains appropriate. The original
paper and its six-module supplement predate the full Lean proof.

## Reference certificates

From the project root, run

```sh
python -B checks/generate_tiles.py --check
```

The generator reconstructs 46 Lean files from the T0, T1, P0 and P1
tables and the reference coordinates. It compares each generated file
with the archived one, normalizing line endings. With `--out DIRECTORY`
it can instead emit the witnesses elsewhere. The independent Lean build
checks the integer calculations, their real geometric consequences,
the exact boundary traces and the gluing of all retained tetrahedra.
The generator is outside the proof's trust base.

## Reproduce the full audit

Use Python 3.11 and Lean 4.14.0. Keep the Mathlib checkout **outside** this folder.
The following example assumes Git and elan are installed, and starts in the
directory containing the PolyHex checkout.

```sh
git clone --branch v4.14.0 --depth 1 https://github.com/leanprover-community/mathlib4.git mathlib4
cd mathlib4
lake exe cache get
cd ../PolyHex/formal
python -B audit.py --mathlib ../../mathlib4 -j 4 --compare audit-report.json --json run.json
```

If using an existing Mathlib v4.14.0 installation, point `--mathlib` at its root
and add `--lean /path/to/lean` as needed. Decrease `-j` to reduce peak memory.
For changes to the proofs omit `--compare` to create a fresh report.
Run `python -B audit.py --stdlib-only` to check the modules that do not
transitively import Mathlib. This smaller check omits the geometric theorem.

The script rebuilds the local modules in a temporary directory, follows imports
and treats warnings as errors. It compares 132 entries of PA, TA and TB against
[`paper/newtables.tex`](../paper/newtables.tex). Each requested `#print axioms`
must resolve at its source location. A check may have an empty dependency list
or use a subset of `propext`, `Classical.choice` and `Quot.sound`. The source
scan rejects proof placeholders, local postulates and native decision shortcuts.
The compiler and the imported library exports are trusted inputs.

The [saved report](audit-report.json) contains one SHA-256 digest per Lean source
and the names, line positions and dependency lists of the selected declarations.
The counts include definitions. They measure reproducibility of the checks.
For the scope of a result, read its type, including all hypotheses.

The local revision 6 archive also includes a second runner at its root.
It rebuilds the proof, checks the declaration types against explicit
examples and runs Lean's kernel replay on the project declarations.
Run it from the directory containing `replay_targets.py`.

```sh
python -B replay_targets.py --mathlib /path/to/mathlib4 --lean lean -j 3
```

## The original six modules in v1.1.0
Use Lean 4.14.0 from the [official release](https://github.com/leanprover/lean4/releases/tag/v4.14.0).
The tested compiler build is `410fab728470`. These six modules need only Lean's standard distribution.
From the repository root, use Python 3.11 to run

```sh
python -B formal/check.py --verbose
```

If necessary add `--lean /path/to/lean`. The script first compares the 132 entries of
the PA, TA and TB lists with the manuscript. It then compiles the modules in dependency
order with a temporary Lean search path and checks the `#print axioms` reports.

| Module | Selected declarations | What the module verifies |
| --- | ---: | --- |
| [Parity](Parity.lean) | 7 | Mod-two elimination, face parity, labels and phase propagation |
| [Boundary](Boundary.md) | 5 | Removing prescribed diagonals from a contradiction certificate |
| [Gluing](Gluing.lean) | 17 | Face intersections using an abstract segment relation and finite table counts |
| [Turns](Turns.md) | 11 | Arithmetic and separation conditions for the two pyramid turns |
| [Projective](Projective.md) | 12 | Transport of weighted points under the given maps and denominators |
| [Weights](Weights.md) | 9 | Exchange equations and agreement for the local completion rules |

Lean reported no axiom dependencies for **61 selected declarations** in this
six-module subset. The archived runner still checks precisely those six files.
The current work on Euclidean geometry and singular chains uses the full audit above.
Appendix C remains a mathematical argument.

## Parity.lean

The seven reported theorems have no axiom dependencies on the tested compiler.
The module treats elimination and back substitution in finite mod-two systems.
It proves that a solution exists exactly when there is no odd contradiction
certificate. It also checks the face-count parity calculation, local labels,
simultaneous reversal on a shared face and propagation of the phase.

The geometric interpretation of triangle equations as boundary chains, removal
of prescribed diagonals and the homology argument remain outside this module.

## Gluing.lean

This module imports only `Init`. On the tested compiler, all 17 theorem reports
read `does not depend on any axioms`. The namespace is `PolyHex.Gluing`.

A region is a predicate on an arbitrary point type. The relation `seg x y z`
means that z lies on the open segment with endpoints x and y. In the intended
affine interpretation this means that z is a convex combination with both
weights strictly positive. The proof uses the segment definition of a face,
including the empty face and the cell itself.

* `convex_union_of_faces` proves that a convex subset covered by faces
  contained in it is itself a face.
* `cross_face`, `glue` and `glue_complex` prove the gluing criterion.
  Each side is face to face internally. Every interface cell belongs to
  both sides and the interface covers the intersection of their carriers.
  These hypotheses concern the two complexes separately and their shared
  cells. No cross-pair intersection condition is required.
* For the key step take x and y in a left cell C and a point z of their
  open segment in a right cell D. Pick any interface cell E containing z.
  The face of C cut out by E forces both endpoints into E. The face of E
  cut out by D then forces them into D. Interchanging left and right proves
  the second face condition.
* `radial_inclusion` and `identify_common_cell` also implement the argument
  using relative interiors. Given a point with the segment extension property
  in both the intersection and an interface cell, the latter equals the
  intersection pointwise. Existence of those points is a geometric input
  to this alternative. The first argument works without them.

The application to the manuscript requires the actual closed cells, their
convexity, conformity on each side and agreement of the interface subdivisions.
These geometric inputs are established separately in the paper.

### Finite checks and counts

The namespace `PolyHex.Gluing.Counts` contains decimal transcriptions of 132
tetrahedra from `paper/newtables.tex`. Lean evaluates the vertex colors,
the three type counts, and the distinct zero edges. The boundary test uses
the vertex sets of the reference parent faces. An edge is counted as internal
to a parent when no single parent face contains both endpoints.

| Table | 2+2 | 3+1 | 4+0 | Zero edges | Internal zero edges |
| --- | ---: | ---: | ---: | ---: | ---: |
| PA | 56 | 26 | 0 | 55 | 50 |
| TA | 22 | 3 | 0 | 18 | 9 |
| TB | 22 | 3 | 0 | 18 | 9 |

`table_cycle` checks the color and incidence conditions for the four successive
pairs of zero edges in the PA cycle, including the return to the starting edge.
`pair_profile` combines two PA, one TA, one TB and two ordinary tetrahedra.
The calculation uses the graph construction's rule that a 2+2 tetrahedron
survives while a 3+1 tetrahedron splits into three. Each matched pair contributes
336 terminal tetrahedra and ten frusta. From the reflection costs, `hexes_per_face`
gives 16,108 cells per boundary face, or 161,080 cells for five pairs.

The global counts are arithmetic consequences of the incidence model in the
paper. In that model, each pair contributes 118 zero edges internal to parents,
nine new frame edges of value zero, three coarse edges of value zero incident
to the new apex and 60 zero edges from the splits. Count the edge from the
kernel point to each black boundary corner only once across all pairs.
For p pairs and b black boundary corners, `zero_count_formula` gives b + 190p.
For five pairs and six black boundary corners this gives 956 zero edges.

The vertex formula uses 398 coarse vertices, 150 shared centers, 956 edge
splits, nine new points on each of 3,760 mixed triangles and the interior
vertices of the reflection fillings. With the incidence and Euler formulas
for the ball, `five_pair_counts` gives 169,204 vertices, 491,368 edges,
483,245 quadrilaterals and 161,080 hexahedra. These are predicted counts.
The module does not construct the global complex or check its coordinates,
the graph orientation, the link equations or the geometric validity of the
tetrahedron lists. Run `python checks/verify_tables.py` for the independent
local geometry and contact checks.
