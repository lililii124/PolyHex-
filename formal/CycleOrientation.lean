import CycleBounds

/-!
# Independent reversals of the prescribed edges

An unoriented path test has the same value on a segment in either
direction. On the grid this suffices even for directed chain equality,
since each selected edge of a bounding cycle lies in K.
-/

namespace PolyHex.Prescribed.Grid
open Cubical
variable {K : Set X} {F q : ℕ}

def SameEdges (Q R : Grid K F q) : Prop :=
  ∀ j, R.edges j = Q.edges j ∨ R.edges j = (Q.edges j).swap

namespace SameEdges
variable {Q R : Grid K F q} (same : SameEdges Q R)

include same

theorem degree_eq (s : Finset (Fin q)) (x : X) :
    Q.degree s x = R.degree s x := by
  classical
  unfold degree
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  rcases same j with h | h
  · rw [h]
  · rw [h]
    exact or_comm

theorem isCycle_iff (s : Finset (Fin q)) : Q.IsCycle s ↔ R.IsCycle s :=
  forall_congr' fun x => by rw [same.degree_eq s x]

theorem bounds_iff (v : Fin q → Bool) :
    Singular.Bounds K Q.edges v ↔ Singular.Bounds K R.edges v := by
  apply exists_congr
  intro chain
  apply forall_congr'
  intro w
  apply forall_congr'
  intro test
  have e :
      (fun j => w (Singular.line (R.edges j).1 (R.edges j).2)) =
        (fun j => w (Singular.line (Q.edges j).1 (Q.edges j).2)) := by
    funext j
    rcases same j with h | h
    · rw [h]
    · rw [h]
      exact (congrArg w (Singular.rev_line (Q.edges j).1 (Q.edges j).2)).symm.trans
        (test.reverse _)
  rw [e]

theorem nullBoundary_iff (v : Fin q → Bool) :
    NullBoundary Q v ↔ NullBoundary R v := by
  rw [← Q.bounds_iff_nullBoundary, ← R.bounds_iff_nullBoundary]
  exact same.bounds_iff v

theorem boundsChain_iff (s : Finset (Fin q)) : Q.BoundsChain s ↔ R.BoundsChain s :=
  same.nullBoundary_iff (fun j => decide (j ∈ s))

theorem conditions_iff : Conditions Q ↔ Conditions R := by
  simp only [Conditions, same.nullBoundary_iff]

end SameEdges

variable (Q : Grid K F q)

/-- Replace the endpoint table while retaining all face and incidence data. -/
def orient (e : Fin q → X × X) (h : ∀ j, e j = Q.edges j ∨ e j = (Q.edges j).swap) :
    Grid K F q where
  quad := Q.quad
  edges := e
  face_edge := Q.face_edge
  distinct := Q.distinct
  twice := Q.twice
  ends f i := by
    rcases h (Q.face_edge f i) with a | a
    · rw [a]
      exact Q.ends f i
    · rw [a]
      rcases Q.ends f i with b | b
      · rw [b]
        exact Or.inr rfl
      · rw [b]
        exact Or.inl rfl
  different := by
    have eq : (fun j => segment ℝ (e j).1 (e j).2) =
        (fun j => segment ℝ (Q.edges j).1 (Q.edges j).2) := by
      funext j
      rcases h j with a | a
      · rw [a]
      · rw [a]
        exact segment_symm ℝ _ _
    rw [eq]
    exact Q.different
  unique := Q.unique
  meet := Q.meet
  skin := Q.skin

def reorient (flip : Fin q → Bool) : Grid K F q :=
  Q.orient (fun j => if flip j then (Q.edges j).swap else Q.edges j)
    (fun j => by cases h : flip j <;> simp [h])

theorem same_reorient (flip : Fin q → Bool) : SameEdges Q (Q.reorient flip) := by
  intro j
  change (if flip j then (Q.edges j).swap else Q.edges j) = Q.edges j ∨
    (if flip j then (Q.edges j).swap else Q.edges j) = (Q.edges j).swap
  split <;> simp

theorem reorient_nullBoundary (flip v : Fin q → Bool) :
    NullBoundary (Q.reorient flip) v ↔ NullBoundary Q v :=
  ((Q.same_reorient flip).nullBoundary_iff v).symm

theorem reorient_conditions (flip : Fin q → Bool) :
    Conditions (Q.reorient flip) ↔ Conditions Q :=
  (Q.same_reorient flip).conditions_iff.symm

#print axioms SameEdges.degree_eq
#print axioms SameEdges.isCycle_iff
#print axioms SameEdges.bounds_iff
#print axioms SameEdges.nullBoundary_iff
#print axioms SameEdges.boundsChain_iff
#print axioms SameEdges.conditions_iff
#print axioms orient
#print axioms reorient_nullBoundary
#print axioms reorient_conditions

end PolyHex.Prescribed.Grid
