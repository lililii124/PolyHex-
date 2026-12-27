import Prescribed
import Cochains

/-!
# Boundary cycles on the prescribed geometric edges

Every endpoint occurs twice on the three sides of a singular triangle.
Testing a directed boundary against the indicator of one geometric point
therefore counts an even number of distinct selected edges there.
-/

namespace PolyHex.Prescribed
open Cubical Parity
local infixl:65 " ⊕₂ " => addBit

variable {K : Set X} {F q : ℕ}

def selectedEdges (v : Fin q → Bool) : Finset (Fin q) :=
  Finset.univ.filter fun j => v j = true

theorem mem_selectedEdges (v : Fin q → Bool) (j : Fin q) :
    j ∈ selectedEdges v ↔ v j = true := by
  simp [selectedEdges]

theorem selectedEdges_mask (s : Finset (Fin q)) :
    selectedEdges (fun j => decide (j ∈ s)) = s := by
  ext j
  simp [mem_selectedEdges]

theorem mask_selectedEdges (v : Fin q → Bool) :
    (fun j => decide (j ∈ selectedEdges v)) = v := by
  funext j
  simp [mem_selectedEdges]

theorem parity_selectedEdges (v : Fin q → Bool) :
    (Boundary.parity v).toNat = (selectedEdges v).card % 2 := by
  unfold selectedEdges
  rw [Finset.card_filter]
  induction q with
  | zero => simp [Boundary.parity]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let t : Fin n → Bool := fun j => v j.succ
    change (v 0 ⊕₂ Boundary.parity t).toNat =
      ((if v 0 then 1 else 0) + ∑ j, if t j then 1 else 0) % 2
    specialize ih t
    cases h : Boundary.parity t <;> rw [h] at ih <;> cases v 0 <;>
      simp [addBit] at ih ⊢ <;> omega

theorem parity_false_iff (v : Fin q → Bool) :
    Boundary.parity v = false ↔ (selectedEdges v).card % 2 = 0 := by
  rw [← parity_selectedEdges]
  cases Boundary.parity v <;> decide

theorem dot_as_parity (v w : Fin q → Bool) :
    dot v w = Boundary.parity (fun j => v j && w j) := by
  induction q with
  | zero => rfl
  | succ n ih =>
    change ((v 0 && w 0) ⊕₂ dot (fun j : Fin n => v j.succ) (fun j => w j.succ)) =
      ((v 0 && w 0) ⊕₂ Boundary.parity (fun j : Fin n => v j.succ && w j.succ))
    rw [ih]

/-- Count each selected edge once whenever either geometric endpoint equals x. -/
noncomputable def Grid.degree (Q : Grid K F q) (s : Finset (Fin q)) (x : X) : ℕ := by
  classical
  exact (s.filter fun j => (Q.edges j).1 = x ∨ (Q.edges j).2 = x).card

def Grid.IsCycle (Q : Grid K F q) (s : Finset (Fin q)) : Prop :=
  ∀ x : X, Q.degree s x % 2 = 0

namespace NullBoundary
variable {Q : Grid K F q} {v : Fin q → Bool}

/-- The endpoint sum vanishes for every marking of the ambient points.
    This uses only equality of directed paths on the unit interval. -/
theorem endpoints (h : NullBoundary Q v) (mark : X → Bool) :
    dot v (fun j => mark (Q.edges j).1 ⊕₂ mark (Q.edges j).2) = false := by
  let w : Singular.Path → Bool := fun p => mark (p 0) ⊕₂ mark (p 1)
  have test : Singular.DirectedTest w := by
    constructor
    intro p r e
    unfold w
    rw [e (Set.left_mem_Icc.mpr zero_le_one), e (Set.right_mem_Icc.mpr zero_le_one)]
  have rim (s : Singular.Simplex K) : Singular.directedRim w s = false := by
    have bit : ∀ a b c : Bool, ((a ⊕₂ b) ⊕₂ (b ⊕₂ c)) ⊕₂ (a ⊕₂ c) = false := by
      decide
    simp only [Singular.directedRim, w, Singular.side, Singular.line, sub_zero, sub_self,
      zero_smul, one_smul, add_zero, zero_add]
    exact bit _ _ _
  obtain ⟨chain, valid⟩ := (Singular.directed_iff_counts K Q.edges v).mpr h
  have vanishes : total chain (Singular.directedRim w) = false := by
    clear valid
    induction chain with
    | nil => rfl
    | cons s chain ih =>
      rw [total, rim, ih]
      rfl
  have eval := (valid w test).symm.trans vanishes
  simpa only [w, Singular.line, sub_zero, sub_self, zero_smul, one_smul, add_zero, zero_add]
    using eval

theorem even_degree (h : NullBoundary Q v) (x : X) :
    Q.degree (selectedEdges v) x % 2 = 0 := by
  classical
  let atPoint : X → Bool := fun y => decide (y = x)
  have count := h.endpoints atPoint
  rw [dot_as_parity, parity_false_iff] at count
  have same :
      (selectedEdges v).filter (fun j => (Q.edges j).1 = x ∨ (Q.edges j).2 = x) =
      selectedEdges (fun j => v j && (atPoint (Q.edges j).1 ⊕₂ atPoint (Q.edges j).2)) := by
    ext j
    obtain ⟨_, ne, _⟩ := Q.side j
    by_cases first : (Q.edges j).1 = x
    · have last : (Q.edges j).2 ≠ x := fun e => ne (first.trans e.symm)
      simp [mem_selectedEdges, atPoint, first, last, addBit]
    · simp [mem_selectedEdges, atPoint, first, addBit]
  unfold Grid.degree
  rw [same]
  exact count

theorem isCycle (h : NullBoundary Q v) : Q.IsCycle (selectedEdges v) :=
  h.even_degree

end NullBoundary

namespace Grid
variable (Q : Grid K F q)

theorem conditions_iff_cycles :
    Conditions Q ↔ F % 2 = 0 ∧
      ∀ v, Q.IsCycle (selectedEdges v) → NullBoundary Q v → (selectedEdges v).card % 2 = 0 :=
  and_congr_right fun _ =>
    ⟨fun h v _ b => (parity_false_iff v).mp (h v b),
      fun h v b => (parity_false_iff v).mpr (h v b.isCycle b)⟩

/-- A finite set of geometric edge indices bounds a continuous singular
    two-chain, with coefficients compared for each parameterized path. -/
def BoundsChain (s : Finset (Fin q)) : Prop :=
  ∃ chain : List (Singular.Simplex K), ∀ a : Singular.Path,
    (Singular.directedSides chain).countP (Singular.pathIndicator a) % 2 =
    (Singular.selectedPaths Q.edges (fun j => decide (j ∈ s))).countP
      (Singular.pathIndicator a) % 2

theorem boundsChain_iff (v : Fin q → Bool) :
    Q.BoundsChain (selectedEdges v) ↔ NullBoundary Q v := by
  unfold BoundsChain
  rw [mask_selectedEdges]
  rfl

theorem boundsChain_isCycle {s : Finset (Fin q)} (h : Q.BoundsChain s) : Q.IsCycle s := by
  have b : NullBoundary Q (fun j => decide (j ∈ s)) := h
  simpa only [selectedEdges_mask] using b.isCycle

theorem conditions_iff_edge_sets :
    Conditions Q ↔ F % 2 = 0 ∧
      ∀ s : Finset (Fin q), Q.IsCycle s → Q.BoundsChain s → s.card % 2 = 0 := by
  rw [Q.conditions_iff_cycles]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h s cycle bound
    specialize h (fun j => decide (j ∈ s))
    rw [selectedEdges_mask] at h
    exact h cycle bound
  · exact fun h v cycle bound => h _ cycle ((Q.boundsChain_iff v).mpr bound)

end Grid

#print axioms parity_selectedEdges
#print axioms NullBoundary.endpoints
#print axioms NullBoundary.even_degree
#print axioms NullBoundary.isCycle
#print axioms Grid.conditions_iff_cycles
#print axioms Grid.boundsChain_isCycle
#print axioms Grid.conditions_iff_edge_sets

end PolyHex.Prescribed
