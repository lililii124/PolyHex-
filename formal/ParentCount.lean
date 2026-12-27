import RetainedPorts
import CenterRegions

/-!
# Counting center splits from the retained tree

Orient each selected edge both ways. A tetrahedron with a selected
parent uses at least two incidences. Each split costs two further
incidences. A pyramid can pay for one such incidence, so at most half
as many centers as prescribed quadrangles are required.
-/

namespace PolyHex.Prescribed.Peaks
open Set Cubical
open scoped Classical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

private theorem sigma_count {A : Type} [Fintype A] (D : A → Type) [∀ i, Finite (D i)] :
    Nat.card (Σ i, D i) = ∑ i, Nat.card (D i) := by
  letI : ∀ i, Fintype (D i) := fun i => Fintype.ofFinite _
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

private theorem count_ones {A : Type} [Fintype A] (D : A → Prop) [DecidablePred D] :
    (∑ i, if D i then 1 else 0) = Nat.card {i // D i} := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

private theorem cuts (p : Peaks r univ z) (split : p.Leftover → Prop) :
    (∑ i : p.Index, if p.Cut split i then 1 else 0) =
      Nat.card {i : p.Leftover // split i} := by
  rw [Fintype.sum_sum_type]
  simp only [Cut,Sum.elim_inl,Sum.elim_inr,if_false,Finset.sum_const_zero,zero_add]
  exact count_ones split

theorem piece_card (p : Peaks r univ z) (split : p.Leftover → Prop) :
    Nat.card (p.Part split) = Nat.card p.Index + 3 * Nat.card {i : p.Leftover // split i} := by
  let D := fun i : p.Index => {a : Fin 4 // p.Cut split i ∨ a = 0}
  have local_count (i : p.Index) :
      Nat.card (D i) = 1 + 3 * (if p.Cut split i then 1 else 0) := by
    change Nat.card {a : Fin 4 // p.Cut split i ∨ a = 0} = _
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
    by_cases h : p.Cut split i <;> simp [h]
    decide
  have e : p.Part split ≃ Σ i, D i :=
    Equiv.subtypeProdEquivSigmaSubtype (fun i a => p.Cut split i ∨ a = 0)
  rw [Nat.card_congr e,sigma_count]
  simp only [local_count,Finset.sum_add_distrib,← Finset.mul_sum,cuts,
    Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,Nat.card_eq_fintype_card]

namespace Retained
variable (R : p.Retained s)

/-- Every directed incidence is one of two orientations of a kept edge. -/
theorem incidence_bound :
    (∑ i : p.Index, Nat.card (R.Next i)) ≤ 2 * Nat.card R.keep := by
  let orient : (↥R.keep × Bool) → Σ i, R.Next i := fun t =>
    if t.2 then
      ⟨R.tree.up s t.1.val,t.1.val,Or.inl ⟨t.1.property,rfl⟩⟩
    else
      ⟨t.1.val,R.tree.up s t.1.val,Or.inr ⟨t.1.property,rfl⟩⟩
  have onto : Function.Surjective orient := by
    rintro ⟨i,j,⟨h,rfl⟩|⟨h,rfl⟩⟩
    · exact ⟨(⟨j,h⟩,true),rfl⟩
    · exact ⟨(⟨i,h⟩,false),rfl⟩
  have le := Nat.card_le_card_of_surjective orient onto
  rw [sigma_count,Nat.card_prod,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool,
    mul_comm] at le
  exact le

private theorem local_budget (i : p.Index) :
    2 * (if p.Cut R.split i then 1 else 0) + 2 * (if i ∈ R.keep then 1 else 0) ≤
      Nat.card (R.Next i) + (if i ∈ range (Sum.inl : Fin F → p.Index) then 1 else 0) := by
  rcases i with f|j
  · have h := R.leaf_count f
    rw [if_neg (show ¬ p.Cut R.split (.inl f) from id),if_pos (R.leaf_kept f),
      if_pos (mem_range_self f)]
    omega
  · rw [if_neg (show Sum.inr j ∉ range (Sum.inl : Fin F → p.Index) by simp)]
    by_cases h : R.split j
    · rw [if_pos (show p.Cut R.split (.inr j) from h)]
      unfold split at h
      split <;> omega
    · rw [if_neg (show ¬ p.Cut R.split (.inr j) from h)]
      by_cases keep : Sum.inr j ∈ R.keep
      · have two' := R.two h ⟨R.tree.up s (.inr j),Or.inr ⟨keep,rfl⟩⟩
        rw [if_pos keep,two']
      · rw [if_neg keep]
        exact Nat.zero_le _

theorem split_bound : 2 * Nat.card {i : p.Leftover // R.split i} ≤ F := by
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ => R.local_budget i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
    cuts,count_ones,count_ones] at le
  have leaves : Nat.card (range (Sum.inl : Fin F → p.Index)) = F := by
    rw [Nat.card_range_of_injective Sum.inl_injective,Nat.card_eq_fintype_card,
      Fintype.card_fin]
  change 2 * Nat.card {i : p.Leftover // R.split i} + 2 * Nat.card R.keep ≤
    (∑ i : p.Index, Nat.card (R.Next i)) + Nat.card (range (Sum.inl : Fin F → p.Index)) at le
  have inc := R.incidence_bound
  omega

theorem piece_bound : 2 * Nat.card (p.Part R.split) ≤ 2 * Nat.card p.Index + 3 * F := by
  rw [p.piece_card]
  have bound := R.split_bound
  omega

/-- The bound on the number of tetrahedra after installing the pyramids
    charges each quadrangle twice. After merging, one of those charges
    disappears. The remaining split costs are controlled by the leaves. -/
theorem piece_budget {T : ℕ} (t : Compatible Q diag T) (hu : U ≤ 8*T + 2*F) :
    Nat.card (p.Part R.split) ≤ 13*T := by
  have merged := p.region_count
  have sides := t.face_bound
  have total := R.piece_bound
  omega

#print axioms piece_budget
#print axioms piece_card
#print axioms incidence_bound
#print axioms split_bound
#print axioms piece_bound

end Retained
end PolyHex.Prescribed.Peaks
