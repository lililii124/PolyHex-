# Eliminating the temporary diagonals

This module proves the finite incidence argument in Section 1.3. It imports
the general elimination theorem from `Parity.lean`. Both modules were checked
with Lean 4.14.0 and its standard library.

## Statement

Index the triangles by `Fin m`. Split their mod-two edge incidence matrix
into three blocks with the same rows.

| Block | Columns | Edge values |
| --- | --- | --- |
| A | Interior or otherwise unknown edges | Variables |
| D | Temporary boundary diagonals | 0 |
| O | Original boundary edges | 1 |

The right-hand side of each equation is the parity of its row in O.
For each diagonal, supply an index of one incident boundary triangle.
That row must have zero entries in A, the corresponding unit vector in D,
and the sum of two unit vectors in O. Geometrically these are the two
original sides of the half-face. The algebra also allows the two indices
to coincide, in which case the two contributions cancel.

`PolyHex.Boundary.solvable_iff_no_odd_original_boundary` proves that the edge
equations have a solution exactly when there is no list of triangle rows
whose sum vanishes on A and D and has odd support on O. A list represents
a mod-two chain, so two occurrences of the same triangle cancel.

The proof starts from a contradiction certificate for A supplied by
`Parity.lean`. The lemma `clear_diagonals` adds a chosen triangle whenever the
corresponding diagonal survives. Each addition keeps every A coefficient,
changes only that diagonal in D, and preserves the right-hand side.
The lemma `parity_trace` equates that right-hand side sum with the parity of
the surviving original edges. Conversely, such an odd original boundary
immediately gives a contradiction certificate for A.

## Scope

The proof applies to arbitrary finite Boolean matrices satisfying the
three row conditions above. The geometry must supply the matrices and
the chosen half-faces. Interpreting matrix sums as simplicial boundaries,
showing that boundaries are cycles, and identifying the resulting homology
classes with the cellular classes of the original quadrangulation remain
outside this module.

## Reproduce

From the repository root, with Lean 4.14.0 on PATH, run the following
PowerShell commands. The compiled modules go under `paper/build`.

```powershell
New-Item -ItemType Directory -Force -Path 'paper/build' | Out-Null
$env:LEAN_PATH = (Resolve-Path -LiteralPath 'paper/build').Path
Push-Location -LiteralPath 'formal'
try {
    lean -o ../paper/build/Parity.olean Parity.lean
    if ($LASTEXITCODE -ne 0) { throw 'Parity failed' }
    lean -o ../paper/build/Boundary.olean Boundary.lean
    if ($LASTEXITCODE -ne 0) { throw 'Boundary failed' }
} finally {
    Pop-Location
}
```

All seven axiom reports in `Parity.lean` and all five in `Boundary.lean`
report no axiom dependencies.
