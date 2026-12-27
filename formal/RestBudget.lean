import LocalRest
import ChannelReduction

/-!
# Counting the tetrahedra in the closed remainders

The allowance is 26 per parent, plus 76 for each pyramid. Each pyramid
is counted once by its prescribed base. The sum counts the local covers
before any further refinement along interfaces between parents.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

namespace Peaks.Retained
variable {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z}
  {s : Q.Selection} (R : p.Retained s)

theorem rest_count (n : p.Part R.split → ℕ) (small : ∀ u, n u ≤ 102)
    (tetra : ∀ u i, u.val.1 = .inr i → n u ≤ 26) :
    Nat.card (Σ u, Fin (n u)) ≤ 26 * Nat.card (p.Part R.split) + 76 * F := by
  classical
  letI := Fintype.ofFinite (p.Part R.split)
  let leaf := fun f => R.owner (R.leaf f)
  have inj : Function.Injective leaf :=
    fun _ _ e => Sum.inl.inj (R.same_source e)
  have counted (W : p.Part R.split → Prop) [DecidablePred W] :
      (∑ u, if W u then 1 else 0) = Nat.card {u // W u} := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  have bases : (∑ u, if u ∈ range leaf then 1 else 0) = F := by
    calc
      _ = Nat.card (range leaf) := counted (fun u => u ∈ range leaf)
      _ = F := by
        rw [Nat.card_range_of_injective inj,Nat.card_eq_fintype_card,Fintype.card_fin]
  have bound (u : p.Part R.split) :
      n u ≤ 26 + 76 * (if u ∈ range leaf then 1 else 0) := by
    split
    · exact small u
    · rename_i outside
      cases e : u.val.1 with
      | inr i => exact tetra u i e
      | inl f =>
        have no : ¬ p.Cut R.split u.val.1 := by rw [e]; exact id
        have eq := p.part_restore R.split u
        rw [e,u.property.resolve_left no] at eq
        exact (outside ⟨f,eq⟩).elim
  have le := Finset.sum_le_sum (s := Finset.univ) (fun u _ => bound u)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,bases,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,mul_comm _ 26] at le
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using le

#print axioms rest_count

namespace RouteMarks.Openings.Channels
variable {R} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A} {b : Fin F → Bool}
  (N : O.Channels b)

theorem rest_tets_parent (h : ReferenceTets) (u : p.Part R.split) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n ≤ 26) ∧
      Nonempty (TetCover n (N.batch u).rest) := by
  obtain ⟨n,cover,sizes⟩ := (N.placed u).rest_tets_cases h
  refine ⟨n,by omega,by omega,?_,cover⟩
  intro i hi
  have no : u ∉ range (fun f => R.owner (R.leaf f)) := by
    rintro ⟨f,rfl⟩
    rw [R.owner_parent] at hi
    exact Sum.inl_ne_inr hi
  have count := (N.placed u).count
  rw [if_neg no] at count
  split at count <;> omega

theorem cover_tets {n : p.Part R.split → ℕ} (C : ∀ u, TetCover (n u) (N.batch u).rest) :
    K = N.support ∪ ⋃ i : Σ u, Fin (n u), Tet ((C i.1).v i.2) := by
  refine N.cover.trans ?_
  rw [iUnion_sigma]
  simp_rw [fun u => (C u).cover]

#print axioms rest_tets_parent
#print axioms cover_tets

end RouteMarks.Openings.Channels
end Peaks.Retained

namespace Routed
variable {t : Compatible Q diag T} (B : Routed t) {b : Fin F → Bool}
  (N : B.openings.Channels b)

theorem rest_budget (h : ReferenceTets) :
    ∃ n : B.Parent → ℕ,
      (∀ u, 0 < n u ∧ n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
      Nonempty (∀ u, TetCover (n u) (N.batch u).rest) ∧
      Nat.card (Σ u, Fin (n u)) ≤ 490 * T := by
  choose n pos small tetra cover using N.rest_tets_parent h
  refine ⟨n,fun u => ⟨pos u,small u,tetra u⟩,⟨fun u => Classical.choice (cover u)⟩,?_⟩
  apply (B.routes.rest_count n small tetra).trans
  have parents : Nat.card (B.peaks.Part B.routes.split) ≤ 13 * T := B.parent_count
  have faces := t.face_bound
  omega

#print axioms rest_budget
end Routed
end PolyHex.Prescribed
