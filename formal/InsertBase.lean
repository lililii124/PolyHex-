import InsertGrid

/-!
# Reading back the opposite faces after stellar insertion

The inserted point occupies slot zero. Removing that slot recovers
exactly the old facet and all points of its closed edges.
-/
namespace PolyHex.Prescribed
open Set Cubical

theorem insert_opposite (w : Fin 4 → X) (v : X) (a : Fin 4) :
    opposite (insertTet w v a) 0 = opposite w a := by
  have e : (insertTet w v a) ∘ (0 : Fin 4).succAbove = w ∘ a.succAbove := by
    funext b
    simp only [Function.comp_apply,Fin.succAbove_zero,insertTet,Fin.cons_succ]
  have r := congrArg range e
  rw [range_comp,range_comp,Fin.range_succAbove,Fin.range_succAbove,
    compl_eq_univ_diff,compl_eq_univ_diff] at r
  exact congrArg (convexHull ℝ) r

variable {w u : Fin 4 → X} {v : X}

theorem child_opposite (hw : AffineIndependent ℝ w)
    (hu : u ∈ children w v) {b : Fin 4} (e : u b = v) :
    v ∈ Tet w ∧ ∃ a, v ∉ opposite w a ∧ opposite u b = opposite w a := by
  have hv := child_sub hu (show v ∈ Tet u from subset_convexHull ℝ _ ⟨b,e⟩)
  have zero : b = 0 := (child_independent hw hu).injective (e.trans (child_center hu hv).symm)
  subst b
  rcases hu with ⟨miss,_⟩|⟨_,a,ha,rfl⟩
  · exact (miss hv).elim
  · exact ⟨hv,a,ha,insert_opposite _ _ _⟩

theorem child_away (hu : u ∈ children w v) (miss : v ∉ Tet u) :
    v ∉ Tet w ∧ u = w := by
  rcases hu with h|⟨_,a,_,rfl⟩
  · exact h
  · exact (miss (subset_convexHull ℝ _ ⟨0,rfl⟩)).elim

#print axioms insert_opposite
#print axioms child_opposite
#print axioms child_away

end PolyHex.Prescribed
