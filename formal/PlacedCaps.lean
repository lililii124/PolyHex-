import PlacedChannels
import EndCaps
import TurnInteriors

/-!
# Cap contacts in every placed batch

A pyramid turn has two terminal caps and three shared slices. Each
single passage has two terminal caps. None of these relative interiors
can meet the closed remainder in the same parent.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Placed
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u} (h : O.Placed b u B)

private theorem turn_missing {g : Fin F} (T : M.TurnChart A g) (d : Bool)
    (i : Fin 4) (f : Fin 6) (e : f = 4 ∨ f = 5) :
    Disjoint (Assembly.relativeInterior ((T.hex d i).face f).body)
      (Residue.rest (p.piece R.split (R.owner (R.leaf g))) (T.region d)) := by
  have inner (k : Fin 5) (lo : k ≠ 0) (hi : k ≠ 4) :
      Disjoint (Assembly.relativeInterior (T.slice d k))
        (Residue.rest (p.piece R.split (R.owner (R.leaf g))) (T.region d)) :=
    (Residue.misses _ _).symm.mono_left (T.slice_interior d k lo hi)
  rcases e with rfl|rfl
  · by_cases first : i = 0
    · subst i
      exact T.terminal_first d
    rw [T.bottom]
    exact inner i.castSucc (by revert i; decide) (by revert i; decide)
  · by_cases last : i = 3
    · subst i
      exact T.terminal_last d
    rw [T.top]
    exact inner i.succ (by revert i; decide) (by revert i; decide)

include h

theorem caps_disjoint (i : Fin B.size) :
    Disjoint ((B.hex i).face 4).body ((B.hex i).face 5).body := by
  cases h with
  | pyramid g T => exact T.cap_disjoint (b g) i
  | tetra _ _ P _ _ cell =>
    rw [cell i]
    exact P.cap_disjoint
  | idle _ _ num => exact (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt num)).elim

theorem caps_missing (i : Fin B.size) (f : Fin 6) (e : f = 4 ∨ f = 5) :
    Disjoint (Assembly.relativeInterior ((B.hex i).face f).body) B.rest := by
  cases h with
  | pyramid g T => exact turn_missing T (b g) i f e
  | tetra _ _ P C _ cell =>
    have eq : C.support = P.hex.cell.body := by
      apply Subset.antisymm
      · exact iUnion_subset (fun j => by rw [cell j])
      · exact (cell i).symm ▸ C.cell_sub i
    rw [cell i,Batch.rest,eq]
    rcases e with rfl|rfl
    · exact P.terminal_first
    · exact P.terminal_last
  | idle _ _ num => exact (Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt num)).elim

#print axioms turn_missing
#print axioms caps_disjoint
#print axioms caps_missing
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Placed
