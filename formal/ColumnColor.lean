import PhysicalColors
import EndCaps

/-!
# One rule for the cap vertices and open columns of a solid stack

A rule only constrains the cap vertices and points off both caps.
All values off the caps may be chosen equal in the local chart.
-/
namespace PolyHex.Prescribed
open Set Cubical Parity Marks
local infixl:65 " ⊕₂ " => addBit
noncomputable section

namespace SolidHex
variable (H : SolidHex)

def Stamp (x : X) (b : Bool) : Prop :=
  (∃ j, (H.face 4).v j = x ∧ oddCorner j = b) ∨
  (∃ j, (H.face 5).v j = x ∧ oddCorner j = b) ∨
  (x ∈ H.cell.body ∧ x ∉ (H.face 4).body ∧ x ∉ (H.face 5).body ∧ b = true)

variable {H} {x : X} {b c : Bool}

theorem Stamp.mem (hx : H.Stamp x b) : x ∈ H.cell.body := by
  rcases hx with ⟨j,rfl,_⟩|⟨j,rfl,_⟩|h
  · exact H.face_sub _ ((H.face _).corners j).1
  · exact H.face_sub _ ((H.face _).corners j).1
  · exact h.1

theorem Stamp.bottom (hx : H.Stamp x b) (dis : Disjoint (H.face 4).body (H.face 5).body)
    (h : x ∈ (H.face 4).body) : ∃ j, (H.face 4).v j = x ∧ oddCorner j = b := by
  rcases hx with e|⟨j,rfl,_⟩|e
  · exact e
  · exact (disjoint_left.mp dis h ((H.face 5).corners j).1).elim
  · exact (e.2.1 h).elim

theorem Stamp.top (hx : H.Stamp x b) (dis : Disjoint (H.face 4).body (H.face 5).body)
    (h : x ∈ (H.face 5).body) : ∃ j, (H.face 5).v j = x ∧ oddCorner j = b := by
  rcases hx with ⟨j,rfl,_⟩|e|e
  · exact (disjoint_left.mp dis ((H.face 4).corners j).1 h).elim
  · exact e
  · exact (e.2.2.1 h).elim

theorem Stamp.unique (hx : H.Stamp x b) (hy : H.Stamp x c)
    (dis : Disjoint (H.face 4).body (H.face 5).body) : b = c := by
  rcases hx with ⟨j,rfl,rfl⟩|⟨j,rfl,rfl⟩|⟨_,lo,hi,rfl⟩
  · obtain ⟨k,hk,rfl⟩ := hy.bottom dis ((H.face 4).corners j).1
    rw [(H.face 4).inj hk]
  · obtain ⟨k,hk,rfl⟩ := hy.top dis ((H.face 5).corners j).1
    rw [(H.face 5).inj hk]
  · rcases hy with ⟨j,rfl,_⟩|⟨j,rfl,_⟩|h
    · exact (lo ((H.face 4).corners j).1).elim
    · exact (hi ((H.face 5).corners j).1).elim
    · exact h.2.2.2.symm

theorem Stamp.column (dis : Disjoint (H.face 4).body (H.face 5).body)
    (j : Fin 4) (hx : x ∈ openSegment ℝ ((H.face 4).v j) ((H.face 5).v j)) :
    H.Stamp x true := by
  have low := ((H.face 4).corners j).1
  have high := ((H.face 5).corners j).1
  have u := H.face_sub 4 low
  have v := H.face_sub 5 high
  refine Or.inr (Or.inr ⟨H.cell.convex.openSegment_subset u v hx,?_,?_,rfl⟩)
  · exact fun h => disjoint_left.mp dis (((H.facet 4).1.2.2.2.2 u v h hx).2) high
  · exact fun h => disjoint_left.mp dis low (((H.facet 5).1.2.2.2.2 u v h hx).1)

#print axioms Stamp
#print axioms Stamp.mem
#print axioms Stamp.bottom
#print axioms Stamp.top
#print axioms Stamp.unique
#print axioms Stamp.column
end SolidHex

namespace Marking
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {E : Marking Q}
  {C : X → Bool} {x y : Fin 4 → X}

theorem Columns.of_stamp (H : SolidHex) (dis : Disjoint (H.face 4).body (H.face 5).body)
    {S : Set X} (cv : Convex ℝ S) (sub : S ⊆ K) (body : H.cell.body ⊆ S)
    {a : X} (ha : a ∈ S) (seed : Bool)
    (value : ∀ u b, H.Stamp u b → C u = edge E a u ⊕₂ seed ⊕₂ b) :
    Columns E C (H.face 4).v (H.face 5).v := by
  refine ⟨S,a,seed,cv,sub,ha,?_,?_,?_⟩
  · intro j
    exact ⟨body (H.face_sub 4 ((H.face 4).corners j).1),value _ _ (Or.inl ⟨j,rfl,rfl⟩)⟩
  · intro j
    exact ⟨body (H.face_sub 5 ((H.face 5).corners j).1),value _ _ (Or.inr (Or.inl ⟨j,rfl,rfl⟩))⟩
  · intro j u hu
    exact value _ _ (SolidHex.Stamp.column dis j hu)

theorem Columns.congr (h : Columns E C x y) {u v : Fin 4 → X}
    (left : ∀ j, x j = u j) (right : ∀ j, y j = v j) : Columns E C u v := by
  rw [← funext left,← funext right]
  exact h

#print axioms Columns.of_stamp
#print axioms Columns.congr
end Marking
end
end PolyHex.Prescribed
