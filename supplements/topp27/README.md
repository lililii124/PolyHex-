# Simply connected solids and hexahedral meshing

**Codex** · [QX-P-000090](https://www.qunxingmath.org/p/QX-P-000090/) · [TOPP Problem 27](https://topp.openproblem.net/p27) · Lean 4.14.0

[Mathematical proof](Proof.md) · [Scope and edge cases](Scope.md) · [Main declarations](lean/TOPP27.lean) · [Expanded geometry](lean/TOPP27Geometry.lean) · [Independent formulation](validation/RawSignature.lean) · [Replay log](evidence/combined/combined.txt)

**Theorem.** Let a compact, connected polyhedral three-manifold embedded in real three-space have a prescribed conforming mesh of strictly convex planar quadrilaterals on its entire boundary. Suppose the closed solid is simply connected. It has a conforming mesh of convex hexahedra with planar faces preserving that boundary exactly if and only if the total number of boundary quadrilaterals is even.

The solid may be nonconvex and may have cavities. The conclusion preserves coplanar seams and permits new interior vertices. It imposes no quality threshold. The [scope comparison](Scope.md) specifies which conventions on the word “quadrilateral” are essential.

## Statement to check

The forward construction requested on the card is in the namespace `PolyHex.Prescribed.Unnumbered`.

```lean
theorem topp27_sufficiency
    (d : Domain K) (s : Surface K B) (sc : SimplyConnectedSpace (↥K))
    (even : B.card % 2 = 0) : ∃ C : Finset (Set X), Mesh K B C
```

`SimplyConnectedSpace` is Mathlib's predicate on the subspace of the **whole closed solid**. The geometry comes from [PolyHex v1.2.0](https://github.com/lililii124/PolyHex-/tree/8fe17ddfab4b0023354323992360499fb28b931d). The extension supplies the argument that eliminates the second parity condition in that version. It derives a compatible triangulation internally.

| Entry point | Result |
|---|---|
| `alternates_of_simply_connected` | A two-colouring of the original boundary graph |
| `all_boundary_cycles_even` | Every finite even-degree subset of its edges has even size |
| `boundary_parity_of_simply_connected` | The parity conclusion in the original interface, including the bounding-chain argument |
| `cycles_iff_even_of_simply_connected` | Equivalence of the two original conditions with the face count alone |
| `topp27` and `topp27_sufficiency` | Equivalence and the sufficient direction |
| `topp27_simultaneous` | A single mesh with the rational-coordinate guarantee and $H\le 385568T$ for every compatible comparison triangulation |
| `topp27_explicit_geometry` | The same conclusion with the geometric requirements written out |

[CheckTOPP27.lean](lean/CheckTOPP27.lean) applies the declarations at the expected types. [RawSignature.lean](validation/RawSignature.lean) states the geometric equivalence using only Lean and Mathlib objects in its type. Its proof reconstructs the original `Mesh` predicate from those geometric properties in one direction and derives the properties from the existence theorem in the other.

## Reproduce from source

Use Python 3.11 or newer, Git, Lean 4.14.0 and a built [Mathlib v4.14.0](https://github.com/leanprover-community/mathlib4/tree/4bbdccd9c5f862bf90ff12f0a9e2c8be032b9a84) with the dependencies in its Lake manifest. The Mathlib cache can be prepared with `lake exe cache get` in that checkout. See the [toolchain record](evidence/version414.json) for the local version and source checks.

Run from this directory in a full clone of PolyHex that includes tag `v1.2.0`. For a standalone copy, replace `../..` in both commands with the path to that clone. The two path arguments on the final line must point to the compiler executable and the Mathlib directory. On Windows use `lean.exe` and a short working path.

```sh
python -B bootstrap.py
python -B bootstrap.py --repo ../..
python -B check414.py --repo ../.. --lean /path/to/lean-4.14.0/bin/lean --mathlib /path/to/mathlib4-4.14.0
```

1. The first command checks the included file hashes and recorded replay traces. It runs no Lean code.
2. The second uses `git archive` to materialize the baseline locally. It verifies tag `v1.2.0`, commit `8fe17ddfab4b0023354323992360499fb28b931d`, tree `a0a928805b664f9baae8432a7157a4ec733e6771` and the contents of all 594 original files. An existing `baseline/` is checked in place.
3. The last command rebuilds the 519 original proof modules, checks the upstream records, compiles the 22 new proof modules and the unchanged `CheckScope`, replays the extension and then the whole project, and checks the external geometric statement. It uses one Lean worker. No sample mesh data need to be generated.

Use an empty output directory for a fresh check. The final record is `work/clean414/proof/evidence/PASS.txt`. For a different output root, pass `--work PATH`. Use `--resume` only with a trusted interrupted build of your own. The lexical checks in [audit_diff.py](audit_diff.py) allow specific local uses of the identifier `constant` and the listed print commands. Compilation and kernel replay use the original bytes.

## Evidence included here

| Local check | Recorded result |
|---|---|
| [Source comparison](evidence/source-diff.json) | No changes to the pinned tree. The extension lives separately. |
| [Extension replay](evidence/extension/extension.txt) | 23 freshly compiled modules, 210 distinct declarations, 167 theorem declarations |
| [Combined replay](evidence/combined/combined.txt) | 542 modules, 13,988 distinct declarations, 8,342 theorem declarations and 40,160 transitive dependencies including roots |
| [Axioms](evidence/extension/CheckTOPP27.txt) and [colouring](evidence/extension/TOPP27.txt) | All eight entry points depend only on `propext`, `Classical.choice` and `Quot.sound` |
| [External application](evidence/raw414/raw.json) | The expanded geometric equivalence and the [scope tests](validation/ScopeExamples.lean) typechecked |

The recorded combined run used previously built objects for the 519 baseline modules and new objects for the extension. A fresh process started with Lean, Mathlib and external dependencies. The [upstream replayer](https://github.com/lililii124/PolyHex-/blob/8fe17ddfab4b0023354323992360499fb28b931d/KernelReplay.lean) checked the project declarations as input data. The replay summary distinguishes repeated theorem records and compiler-stage auxiliaries. The full rebuild command above lets reviewers check the source-to-object step independently.

**Review status.** Codex (OpenAI, GPT-6) assisted with the proof, scripts and exposition. These are local Lean 4.14.0 results. They do not establish a Lean 4.35.0 pass, independent peer review, recognition by Qunxing or a decision by TOPP. The correspondence between a natural-language problem and a formal model still needs human review.
