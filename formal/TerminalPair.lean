import PlacedChannels

/-!
# The two terminal faces in a traversed parent

A terminal is a whole cap contained in the boundary of the parent.
Only the first and last bands can meet that boundary. Maximality of a
facet identifies every terminal with the corresponding closed trace.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Cubical Set

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}

def Batch.Terminal (B : O.Batch u) (D : Set X) : Prop :=
  ∃ i f, (f = 4 ∨ f = 5) ∧ ((B.hex i).face f).body = D ∧ D ⊆ frontier (p.piece R.split u)

#print axioms Batch.Terminal

namespace Placed

private theorem end_band {g : Fin F} (T : M.TurnChart A g) (d : Bool) (i : Fin 4)
    (hit : (T.body d i ∩ frontier (p.piece R.split (R.owner (R.leaf g)))).Nonempty) :
    i = 0 ∨ i = 3 := by
  rw [T.trace] at hit
  split at hit
  · exact Or.inl ‹i = 0›
  split at hit
  · exact Or.inr ‹i = 3›
  exact (not_nonempty_empty hit).elim

private theorem turn_terminals {g : Fin F} (T : M.TurnChart A g) (d : Bool) (S : Set X) :
    (O.turnBatch T d).Terminal S ↔ S = (Q.quad g).body ∨ S = T.C.cap := by
  constructor
  · rintro ⟨i,f,_,rfl,bd⟩
    have facet := (T.hex d i).facet f
    have sub := subset_inter ((T.hex d i).face_sub f) bd
    rcases end_band T d i (facet.1.1.mono sub) with rfl|rfl
    · exact Or.inl (facet.2 _ (turn_base T d).1 (sub.trans (T.start_trace d).subset))
    · have last := (T.hex d 3).facet 5
      rw [T.last_face] at last
      exact Or.inr (facet.2 _ last.1 (sub.trans (T.finish_trace d).subset))
  · rintro (rfl|rfl)
    · exact ⟨(0 : Fin 4),4,Or.inl rfl,T.first_face d,(T.start_trace d).symm.subset.trans inter_subset_right⟩
    · exact ⟨(3 : Fin 4),5,Or.inr rfl,T.last_face d,(T.finish_trace d).symm.subset.trans inter_subset_right⟩

variable (h : O.Placed b u B)
include h

theorem terminal_pair (pos : 0 < B.size) :
    ∃ D E, Disjoint D E ∧ (∀ S, B.Terminal S ↔ S = D ∨ S = E) ∧
      B.support ∩ frontier (p.piece R.split u) = D ∪ E := by
  cases h with
  | pyramid g T => exact ⟨_,_,T.separate,turn_terminals T (b g),T.region_trace (b g)⟩
  | tetra _ _ P C _ cell =>
    let i : Fin C.size := ⟨0,pos⟩
    have eq : C.support = P.hex.cell.body := by
      apply Subset.antisymm
      · exact iUnion_subset (fun j => by rw [cell j])
      · exact (cell i).symm ▸ C.cell_sub i
    have trace := P.hex_trace.symm.subset.trans inter_subset_right
    refine ⟨(P.hex.face 4).body,(P.hex.face 5).body,?_,?_,by rw [eq,P.hex_trace]⟩
    · rw [P.hex_entry,P.hex_exit]
      exact P.separate
    · intro S
      constructor
      · rintro ⟨j,f,hf,rfl,_⟩
        rw [cell j]
        rcases hf with rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl|rfl)
        · exact ⟨i,4,Or.inl rfl,by rw [cell i],subset_union_left.trans trace⟩
        · exact ⟨i,5,Or.inr rfl,by rw [cell i],subset_union_right.trans trace⟩
  | idle _ _ num => exact (Nat.not_lt_zero _ (lt_of_lt_of_eq pos num)).elim

theorem boundary_end (i : Fin B.size) {x : X}
    (hx : x ∈ (B.hex i).cell.body ∩ frontier (p.piece R.split u)) :
    ∃ f, (f = 4 ∨ f = 5) ∧ x ∈ ((B.hex i).face f).body ∧
      ((B.hex i).face f).body ⊆ frontier (p.piece R.split u) := by
  cases h with
  | pyramid g T =>
    rcases end_band T (b g) i ⟨x,hx⟩ with rfl|rfl
    · refine ⟨4,Or.inl rfl,?_⟩
      rw [turnBatch_hex,T.first_face]
      exact ⟨(T.start_trace (b g)).subset hx,(T.start_trace (b g)).symm.subset.trans inter_subset_right⟩
    · refine ⟨5,Or.inr rfl,?_⟩
      rw [turnBatch_hex,T.last_face]
      exact ⟨(T.finish_trace (b g)).subset hx,(T.finish_trace (b g)).symm.subset.trans inter_subset_right⟩
  | tetra _ _ P _ _ cell =>
    rw [cell i] at hx ⊢
    have trace := P.hex_trace.symm.subset.trans inter_subset_right
    rcases P.hex_trace.subset hx with first|last
    · exact ⟨4,Or.inl rfl,first,subset_union_left.trans trace⟩
    · exact ⟨5,Or.inr rfl,last,subset_union_right.trans trace⟩
  | idle _ _ num => exact (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt num)).elim

#print axioms end_band
#print axioms turn_terminals
#print axioms terminal_pair
#print axioms boundary_end

end Placed
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
