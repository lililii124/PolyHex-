import PyramidCharge

/-!
# Uniform charge for one replacement

The generated bodies form a subset of a finite union. Each union is
bounded from above by summing the weights of all contributing bodies,
even if a body admits multiple names. A second counting assumption
on the generated list is unnecessary.
-/
namespace PolyHex.Prescribed
open Cubical Set
open scoped Classical
noncomputable section

private theorem union_charge {α : Type} [DecidableEq α] (w : α → ℕ) (A B : Finset α) :
    ∑ x ∈ A ∪ B, w x ≤ (∑ x ∈ A, w x) + ∑ x ∈ B, w x := by
  rw [← Finset.sum_union_inter]
  exact Nat.le_add_right _ _

private theorem family_charge {α β : Type} [DecidableEq β] (w : β → ℕ)
    (s : Finset α) (A : α → Finset β) :
    (∑ x ∈ s.biUnion A, w x) ≤ ∑ i ∈ s, ∑ x ∈ A i, w x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s miss ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert miss]
    exact (union_charge _ _ _).trans (Nat.add_le_add_left ih _)

variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {r : Compatible Q diag U} {f : Fin F} {z : X}

namespace PyramidStep

def children (t : Compatible Q diag T) (f : Fin F) (z : X) (i : Fin T) : Finset (Set X) :=
  if Q.diagPoint diag f ∈ Tet (t.vertices i) then
    (Finset.univ.filter (fun a => Q.diagPoint diag f ∉ opposite (t.vertices i) a)).biUnion
      (fun a => {peak z (opposite (t.vertices i) a)})
  else {Tet (t.vertices i)}

def bases (Q : Grid K F q) (diag : Fin F → Bool) (f : Fin F) (z : X) : Finset (Set X) :=
  Finset.univ.biUnion (fun b => {peak z (Q.triangle diag (f,b))})

theorem children_le (t : Compatible Q diag T) (f : Fin F) (hz : z ∈ interior K) (i : Fin T) :
    ∑ E ∈ children t f z i, tetWeight K E ≤ tetWeight K (Tet (t.vertices i)) := by
  unfold children
  split
  · rename_i hi
    refine (family_charge _ _ _).trans ?_
    simp only [Finset.sum_singleton]
    exact t.pair_charge f i hz hi
  · exact (Finset.sum_singleton _ _).le

theorem bases_le (Q : Grid K F q) (diag : Fin F → Bool) (f : Fin F) (hz : z ∈ interior K) :
    ∑ E ∈ bases Q diag f z, tetWeight K E ≤ 8 := by
  unfold bases
  refine (family_charge _ _ _).trans ?_
  simp only [Finset.sum_singleton]
  refine (Finset.sum_le_sum (g:=fun _ => 4) (fun b _ => base_charge hz Q diag (f,b))).trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,smul_eq_mul]

theorem contained (p : PyramidStep t f z r) :
    Finset.univ.image (fun j => Tet (r.vertices j)) ⊆
      (Finset.univ.biUnion (children t f z)) ∪ bases Q diag f z := by
  intro E hE
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hE
  apply Finset.mem_union.mpr
  rcases p.generated j with ⟨b,eq⟩|⟨i,hi⟩
  · exact Or.inr (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,Finset.mem_singleton.mpr eq⟩)
  refine Or.inl (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩)
  unfold children
  rcases hi with ⟨miss,eq⟩|⟨hit,a,miss,eq⟩
  · rw [if_neg miss]
    exact Finset.mem_singleton.mpr eq
  · rw [if_pos hit]
    exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss⟩,
      Finset.mem_singleton.mpr eq⟩

theorem cost_le (p : PyramidStep t f z r) : r.cost ≤ t.cost + 8 := by
  have bound := Finset.sum_le_sum_of_subset (f:=tetWeight K) p.contained
  rw [Finset.sum_image (fun _ _ _ _ eq => r.nodup eq)] at bound
  refine (bound.trans (union_charge _ _ _)).trans (Nat.add_le_add ?_ (bases_le Q diag f p.inside))
  exact (family_charge _ _ _).trans
    (Finset.sum_le_sum (fun i _ => children_le t f p.inside i))

#print axioms children_le
#print axioms bases_le
#print axioms contained
#print axioms cost_le

end PyramidStep
end
end PolyHex.Prescribed
