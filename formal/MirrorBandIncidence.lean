import MirrorBandSites

/-!
# Shared sites of two different upper patches

A nontrivial contact is either a whole edge or the vertical edge of an
odd column. The latter uses a common split point. A singleton is recorded
as a whole segment with equal endpoints.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed

def sides : Cell → List (Site × Site)
  | none => [((true,0),(true,1)),((true,1),(true,2)),
      ((true,2),(true,3)),((true,3),(true,0))]
  | some k => [(source k,first k),(source k,last k)]

def vertical : Cell → Option (Fin 4)
  | some (i,false) => some (odd i)
  | _ => none

abbrev Whole (c : Cell) (p q : Site) : Prop :=
  (p = q ∧ p ∈ nodes c) ∨ (p,q) ∈ sides c ∨ (q,p) ∈ sides c

def common (r s : Cell) : List Site := (nodes r).filter (fun p => decide (p ∈ nodes s))

abbrev Cert (r s : Cell) (p q : Site) : Prop :=
  (Whole r p q ∧ Whole s p q) ∨
  (p = (true,p.2) ∧ q = (false,p.2) ∧ vertical r = some p.2 ∧ vertical s = some p.2)

def certified (r s : Cell) : Bool :=
  match common r s with
  | [] => true
  | [a] => decide (Cert r s a a)
  | [a,b] => decide (Cert r s a b)
  | _ => false

set_option maxHeartbeats 1200000 in
theorem all_certified : ∀ r s, r ≠ s → certified r s = true := by decide

theorem pair_cert {r s} (ne : r ≠ s) : names r ∩ names s = ∅ ∨
    ∃ p q, names r ∩ names s = {p,q} ∧ Cert r s p q := by
  have eq : names r ∩ names s = {p | p ∈ common r s} := by
    ext p
    simp [common,names]
  rw [eq]
  have h := all_certified r s ne
  unfold certified at h
  cases hx : common r s with
  | nil => exact Or.inl (by ext p; simp)
  | cons a tail =>
    rw [hx] at h
    cases tail with
    | nil => exact Or.inr ⟨a,a,by ext p; simp,of_decide_eq_true h⟩
    | cons b rest =>
      cases rest with
      | nil => exact Or.inr ⟨a,b,by ext p; simp,of_decide_eq_true h⟩
      | cons d ds => contradiction

namespace Model
variable (D : Model)

theorem seam {r s} (ne : r ≠ s) : D.patch r ∩ D.patch s = ∅ ∨
    ∃ p q, D.patch r ∩ D.patch s = segment ℝ (D.point p) (D.point q) ∧ Cert r s p q := by
  rw [D.patch_inter]
  rcases pair_cert ne with e|⟨p,q,e,h⟩
  · rw [e,image_empty,convexHull_empty]
    exact Or.inl rfl
  · rw [e,image_pair,convexHull_pair]
    exact Or.inr ⟨p,q,rfl,h⟩

theorem separation (r s) (ne : r ≠ s) : ∃ a b, D.patch r ∩ D.patch s ⊆ segment ℝ a b := by
  rcases D.seam ne with e|⟨p,q,e,_⟩
  · exact ⟨0,0,e.subset.trans (empty_subset _)⟩
  · exact ⟨_,_,e.subset⟩

#print axioms seam
#print axioms separation
end Model
#print axioms all_certified
#print axioms pair_cert
end PolyHex.MirrorBand
