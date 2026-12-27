# Distinct base edges

[Matching.lean](Matching.lean) proves the assignment step in Section 3
from finite incidences alone. From the repository root run

```sh
lean formal/Matching.lean
```

The module imports only `Std`. Lean 4.14.0 checked all nine reported
theorems without any axiom dependencies.

## Interface

Use any edge type `E` with decidable equality. The input
`edge : Fin n → Fin 4 → E` gives the four edge names of each face.
The function `PolyHex.Matching.chooseBase edge` returns one slot per
face. Its correctness theorem `chooseBase_valid` assumes that the four
names on each face are distinct and that three incidences of a common
edge always include two from the same face. In particular, different
faces select different edge names.

The theorem `distinct_base_edges` gives the existential statement under
that same upper bound. The version `quadrangulation_matching` accepts
`ExactlyTwoFaces`, which requires every edge of the given edge type to
occur on precisely two distinct faces. The geometry supplies the table
and the incidence hypotheses. The proof needs neither a preliminary
matching nor an even number of faces.

## Construction

1. Keep slots 0 and 1 on each face. Each name now occurs in at most two
   slots. During recursion two slots of one face may have the same name.
2. Remove the first row, with names \(a,b\), and replace \(a\) by \(b\)
   in every remaining row. Each of the two old names occurs at most once
   in the tail. If they coincide, neither occurs in the tail. Thus the
   merged name occurs at most twice, preserving the induction hypothesis.
3. Solve the shorter table. The selected slots still have distinct
   original names, since equality of original names implies equality
   after merging. They cannot use both \(a\) and \(b\), since that would
   repeat the merged name. Scan the original names at the selected
   slots. Choose \(b\) in the removed row if the scan finds \(a\), and
   choose \(a\) otherwise.

The proof certifies the slot choices. The correspondence between a
base edge and a lateral triangular facet of a pyramid belongs to the
geometric construction.

## Cube example

To reproduce the sample calculation in memory, run this PowerShell
snippet from the repository root with Lean on PATH.

```powershell
$OutputEncoding = [System.Text.UTF8Encoding]::new($false)
$source = Get-Content -LiteralPath 'formal/Matching.lean' -Raw -Encoding UTF8
$example = @'
open PolyHex.Matching
def cube (i : Fin 6) (j : Fin 4) : Nat :=
  let rows := #[#[0,1,2,3], #[4,5,6,7], #[0,8,4,9],
                #[2,10,6,11], #[1,8,5,10], #[3,9,7,11]]
  rows[i.val]![j.val]!
def testFaces : List (Fin 6) := [0,1,2,3,4,5]
#eval testFaces.map (fun i => (chooseBase cube i).val)
#eval testFaces.map (fun i => cube i (chooseBase cube i))
'@
($source + [Environment]::NewLine + $example) | lean --stdin
```

For the six faces in the order \(X_0,X_1,Y_0,Y_1,Z_0,Z_1\), the slots
are `[0, 0, 1, 0, 0, 0]` and the chosen edge names are
`[0, 4, 8, 2, 1, 3]`. This example exercises the case in which merging
creates a row with two equal names.
