import PyramidBudget
import AllPeaks

/-!
# Accounting for the two prescribed cones per face

Every installed cone contributes four units of cost for one actual
tetrahedron. Distinct prescribed triangles give different cones by their
exact traces on the frontier. This recovers six units per processed
quadrilateral in the final conversion from cost to cell count.
-/

namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X}

theorem Compatible.cone_skin_vertices (r : Compatible Q diag U) (i : Fin U)
    (j : Fin F × Bool) {a : X} (ha : a ∈ interior K)
    (eq : Tet (r.vertices i) = peak a (Q.triangle diag j)) :
    skinVertices K (Tet (r.vertices i)) = range (r.vertices i) \ {a} := by
  rw [tetra_skin K (r.independent i)]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx,fr⟩
    exact ⟨hx,fun e => fr.2 ((show x = a from e).symm ▸ ha)⟩
  · rintro x ⟨hx,ne⟩
    have hit := (mem_insert_iff.mp (r.cone_vertices i j eq hx)).resolve_left ne
    exact ⟨hx,(Q.triangle_skin diag x).mpr ⟨j,hit⟩⟩

theorem Compatible.cone_weight (r : Compatible Q diag U) (i : Fin U)
    (j : Fin F × Bool) {a : X} (ha : a ∈ interior K)
    (eq : Tet (r.vertices i) = peak a (Q.triangle diag j)) :
    tetWeight K (Tet (r.vertices i)) = 4 := by
  have size : (range (r.vertices i)).ncard = 4 := by
    rw [← image_univ,ncard_image_of_injective _ (r.independent i).injective,ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [tetWeight,r.cone_skin_vertices i j ha eq,
    ncard_diff_singleton_of_mem (r.cone_apex i j ha eq) (finite_range _),size]
  decide

namespace Peaks

theorem cone_indices (p : Peaks r Set.univ z) :
    ∃ e : (Fin F × Bool) ↪ Fin U,
      ∀ j, Tet (r.vertices (e j)) = peak (z j.1) (Q.triangle diag j) := by
  have chooseOne (j : Fin F × Bool) :
      ∃ i, Tet (r.vertices i) = peak (z j.1) (Q.triangle diag j) :=
    p.base _ (mem_univ _) _
  choose e he using chooseOne
  have injective : Function.Injective e := by
    intro j k same
    apply Q.triangle_injective diag
    rw [← r.cone_frontier (e j) j (p.inside _ (mem_univ _)) (he j),
      ← r.cone_frontier (e k) k (p.inside _ (mem_univ _)) (he k),same]
  exact ⟨⟨e,injective⟩,he⟩

theorem lower (p : Peaks r Set.univ z) : U + 6*F ≤ r.cost := by
  obtain ⟨e,he⟩ := p.cone_indices
  let slack (i : Fin U) := tetWeight K (Tet (r.vertices i)) - 1
  have all : U + ∑ i, slack i = r.cost := by
    have total : ∑ i : Fin U, (1 : ℕ) = U := by simp
    calc
      _ = (∑ i : Fin U, (1 : ℕ)) + ∑ i, slack i := congrArg (· + ∑ i, slack i) total.symm
      _ = r.cost := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        exact Nat.add_sub_of_le (tetWeight_one _ _)
  have unit (j : Fin F × Bool) : slack (e j) = 3 := by
    unfold slack
    rw [r.cone_weight (e j) j (p.inside _ (mem_univ _)) (he j)]
  have cones : (∑ i ∈ Finset.univ.image e, slack i) = 6*F := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective h)]
    simp only [unit,Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool,smul_eq_mul]
    ring
  rw [← all,← cones]
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset (Finset.subset_univ _)) _

end Peaks

theorem peaks_bound (step : PyramidSteps) (d : Domain K) (t : Compatible Q diag T) :
    ∃ U, ∃ r : Compatible Q diag U, ∃ z, Peaks r Set.univ z ∧
      (Q.Rational → t.Rational → r.Rational) ∧ U ≤ 8*T+2*F ∧ U ≤ 12*T := by
  obtain ⟨U,r,z,p,rat,cap⟩ := all_peaks_aux step (fun s => s.cost) 8
    (fun h => h.cost_le) d t
  have bound := p.lower.trans (cap.trans (Nat.add_le_add_right t.cost_high (8*F)))
  have small := t.face_bound
  exact ⟨U,r,z,p,rat,by omega,by omega⟩

#print axioms Compatible.cone_skin_vertices
#print axioms Compatible.cone_weight
#print axioms Peaks.cone_indices
#print axioms Peaks.lower
#print axioms peaks_bound

end PolyHex.Prescribed
