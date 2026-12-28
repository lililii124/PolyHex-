import InsideFaces

namespace PolyHex.Topp
open Cubical Prescribed Set
open scoped Classical
noncomputable section
variable {K : Set X} {n F q : ℕ} {Q : Grid K F q} {δ : Fin F → Bool}
    {r : Compatible Q δ n}

def extend (z : Panel r → F2) (S : Set X) : F2 :=
  ∑ e : Panel r, if e.val = S then z e else 0

theorem extend_in (z : Panel r → F2) (e : Panel r) : extend z e.val = z e := by
  unfold extend
  rw [Finset.sum_eq_single e]
  · simp
  · intro f _ ne
    exact if_neg (fun eq => ne (Subtype.ext eq))
  · simp

theorem extend_out (z : Panel r → F2) (S : Set X) (out : S ∉ panels r) :
    extend z S = 0 := by
  apply Finset.sum_eq_zero
  intro e _
  apply if_neg
  intro eq
  exact out (Eq.mp (congrArg (fun t => t ∈ panels r) eq) e.property)

theorem balance (z : Panel r → F2) (i : Fin n) :
    onCell Panel.left Panel.right z i = ∑ k : Fin 4, extend z (opposite (r.vertices i) k) := by
  unfold onCell extend
  rw [Finset.sum_comm (s := Finset.univ (α := Fin 4))]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : Facet (cell r i) e.val
  · obtain ⟨j,hj,_⟩ := (tet_facet_iff (r.independent i) _).mp h
    have a := (e.owners i).mp h
    rw [if_pos (a.imp Eq.symm Eq.symm),Finset.sum_eq_single j,if_pos hj.symm]
    · intro k _ ne
      exact if_neg (fun eq => ne (opposite_injective (r.independent i) (eq.symm.trans hj.symm)))
    · simp
  · have no : ¬ (e.left = i ∨ e.right = i) :=
      fun d => h ((e.owners i).mpr (d.imp Eq.symm Eq.symm))
    rw [if_neg no]
    symm
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro eq
    apply h
    rw [eq]
    exact opposite_facet (r.independent i) k

theorem cell_sum (w : Set X → F2)
    (skin : ∀ S, (∃ i, Facet (cell r i) S) → S ⊆ frontier K → w S = 0)
    (closed : ∀ i, ∑ k : Fin 4, w (opposite (r.vertices i) k) = 0) :
    ∀ i, onCell Panel.left Panel.right (fun e : Panel r => w e.val) i = 0 := by
  intro i
  rw [balance,← closed i]
  apply Finset.sum_congr rfl
  intro j _
  let S := opposite (r.vertices i) j
  have fac : ∃ i, Facet (cell r i) S := ⟨i,opposite_facet (r.independent i) j⟩
  by_cases h : S ∈ panels r
  · exact extend_in (fun e : Panel r => w e.val) ⟨S,h⟩
  · exact (extend_out _ S h).trans (skin S fac (by_contra fun a => h ⟨fac,a⟩)).symm

theorem two_hits (w : Fin 4 → F2) (zero : ∑ k, w k = 0) (j : Fin 4)
    (act : w j ≠ 0) : ∃ k, j ≠ k ∧ w k ≠ 0 := by
  by_contra no
  apply act
  rw [Finset.sum_eq_single j] at zero
  · exact zero
  · exact fun k _ ne => by_contra (fun a => no ⟨k,ne.symm,a⟩)
  · simp

theorem slots_eq (w : Fin 4 → F2) (zero : ∑ k, w k = 0)
    (j k : Fin 4) (jk : j ≠ k) (rest : ∀ t, j ≠ t → k ≠ t → w t = 0) :
    w j = w k := by
  have cut : ∑ i ∈ ({j,k} : Finset (Fin 4)), w i = ∑ i, w i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ miss
    exact rest i (fun eq => miss (eq ▸ Finset.mem_insert_self _ _))
      (fun eq => miss (eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  rw [Finset.sum_pair jk,zero] at cut
  exact (add_zero_iff_same _ _).mp cut

#print axioms balance
#print axioms cell_sum
#print axioms slots_eq
end
end PolyHex.Topp
