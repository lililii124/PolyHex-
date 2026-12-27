import BoundaryPhase
import ColumnColor

/-!
# Extending all parent-interior assignments at once

A point interior to one convex parent cannot occur in a different
closed parent. Hence all remaining choices are independent.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical Parity Marks
local infixl:65 " ⊕₂ " => addBit
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  (O : M.Openings A) {E : Marking Q} (D : M.Phases E)


open scoped Classical

def Local (u : p.Part R.split) (l C : X → Bool) : Prop :=
  EqOn C l (interior (p.piece R.split u)) ∧
  EqOn C (O.border D) (frontier (p.piece R.split u))

theorem Local.value {O : M.Openings A} {D : M.Phases E} {u : p.Part R.split}
    {l C : X → Bool} (h : O.Local D u l C) {x : X} {b : Bool}
    (hx : x ∈ p.piece R.split u) (hi : l x = b)
    (hf : x ∈ frontier (p.piece R.split u) → O.border D x = b) : C x = b := by
  by_cases inside : x ∈ interior (p.piece R.split u)
  · exact (h.1 inside).trans hi
  have fr : x ∈ frontier (p.piece R.split u) := ⟨subset_closure hx,inside⟩
  exact (h.2 fr).trans (hf fr)

theorem local_glue (l : p.Part R.split → X → Bool) :
    ∃ C : X → Bool, (∀ x ∈ frontier K, C x = false) ∧ ∀ u, O.Local D u (l u) C := by
  let C := fun x => if h : ∃ u, x ∈ interior (p.piece R.split u)
    then l h.choose x else O.border D x
  have outside (x) (no : ¬∃ u, x ∈ interior (p.piece R.split u)) :
      C x = O.border D x := by
    unfold C
    rw [dif_neg no]
  refine ⟨C,?_,?_⟩
  · intro x hx
    refine (outside x ?_).trans (O.border_skin D hx)
    rintro ⟨u,hu⟩
    exact hx.2 (interior_mono (p.piece_in R.split u) hu)
  · intro u
    constructor
    · intro x hx
      have hit : ∃ v, x ∈ interior (p.piece R.split v) := ⟨u,hx⟩
      unfold C
      rw [dif_pos hit,p.piece_private R.split u x hx hit.choose (interior_subset hit.choose_spec)]
    · intro x hx
      apply outside x
      rintro ⟨v,hv⟩
      have closed : IsClosed (p.piece R.split u) := (p.piece_compact R.split u).isClosed
      have eq : u = v := p.piece_private R.split v x hv u (closed.closure_subset hx.1)
      exact hx.2 (eq.symm ▸ hv)

#print axioms Local
#print axioms Local.value
#print axioms local_glue
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
