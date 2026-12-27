import HalfTemplateBoundary

/-!
# Traces of each reference quadrilateral on each side

The faces of the triangle restrict to extreme subsets of each tile.
Each restriction is generated exactly by the listed vertices on that
side. This also describes the endpoint contacts of opposite halves.
-/

namespace PolyHex.HalfTemplate
open Cubical Set
noncomputable section

def base : Fin 3 → X := ![s,i,m]

theorem base_range : range base = {s,i,m} := by
  ext x
  simp only [mem_range, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem independent : AffineIndependent ℝ base := by
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro w mass eq
  rw [Finset.weightedVSub_eq_linear_combination _ mass, Fin.sum_univ_three] at eq
  rw [Fin.sum_univ_three] at mass
  have x : w 0 * 0 + w 1 * 10 + w 2 * 0 = 0 := congrFun eq 0
  have y : w 0 * 0 + w 1 * 0 + w 2 * 10 = 0 := congrFun eq 1
  intro j
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with rfl | rfl | rfl <;>
    linarith only [mass,x,y]

theorem side_extreme (a b : Fin 3) : IsExtreme ℝ triangle (segment ℝ (base a) (base b)) := by
  have sub : ({base a, base b} : Set X) ⊆ range base :=
    insert_subset_iff.mpr ⟨mem_range_self _, singleton_subset_iff.mpr (mem_range_self _)⟩
  have h := StellarMap.eval_extreme independent (Set.Subset.refl _)
    (Stellar.face_extreme (base ⁻¹' {base a, base b}))
  rw [StellarMap.eval_simplex, StellarMap.eval_face, image_preimage_eq_of_subset sub,
    convexHull_pair, base_range] at h
  exact h

theorem trace_extreme (k : Fin 5) (a b : Fin 3) :
    IsExtreme ℝ (quad k).body ((quad k).body ∩ segment ℝ (base a) (base b)) := by
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy z hz line
  obtain ⟨u,v⟩ := (side_extreme a b).2 (subset k hx) (subset k hy) hz.2 line
  exact ⟨⟨hx,u⟩,⟨hy,v⟩⟩

private theorem trace_nodes (k : Fin 5) (a b : Fin 3) :
    (quad k).body ∩ segment ℝ (base a) (base b) = convexHull ℝ
      (node '' {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ (base a) (base b)}) := by
  have cv := (convex_convexHull ℝ (range (quad k).v)).inter
    (convex_segment (base a) (base b))
  refine (PyramidFaces.generated_by_vertices cv (trace_extreme k a b)).trans ?_
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨⟨j,rfl⟩,_,hx⟩
    rw [corner] at hx
    exact ⟨layout k j, ⟨⟨j,rfl⟩,hx⟩, (corner k j).symm⟩
  · rintro ⟨r,⟨⟨j,rfl⟩,hr⟩,rfl⟩
    have mem : node (layout k j) ∈ range (quad k).v := ⟨j,corner k j⟩
    exact ⟨mem, subset_convexHull ℝ _ mem, hr⟩

theorem trace_si (k : Fin 5) :
    (quad k).body ∩ segment ℝ s i = ![∅, segment ℝ s i, {i}, ∅, {s}] k := by
  have eq : {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ s i} =
      ![∅, {0,1}, {1}, ∅, {0}] k := by
    ext r
    rw [mem_setOf_eq, node_si]
    fin_cases k <;> simp <;> revert r <;> decide
  refine (trace_nodes k 0 1).trans ?_
  change convexHull ℝ (node '' {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ s i}) = _
  rw [eq]
  fin_cases k <;> simp [image_insert_eq, convexHull_pair, node_outer.1, node_outer.2.1]

theorem trace_im (k : Fin 5) :
    (quad k).body ∩ segment ℝ i m = ![∅, {i}, segment ℝ i m, {m}, ∅] k := by
  have eq : {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ i m} =
      ![∅, {1}, {1,2}, {2}, ∅] k := by
    ext r
    rw [mem_setOf_eq, node_im]
    fin_cases k <;> simp <;> revert r <;> decide
  refine (trace_nodes k 1 2).trans ?_
  change convexHull ℝ (node '' {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ i m}) = _
  rw [eq]
  fin_cases k <;> simp [image_insert_eq, convexHull_pair, node_outer.2.1, node_outer.2.2.1]

theorem trace_sm (k : Fin 5) :
    (quad k).body ∩ segment ℝ s m =
      ![∅, {s}, {m}, segment ℝ d m, segment ℝ s d] k := by
  have eq : {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ s m} =
      ![∅, {0}, {2}, {3,2}, {0,3}] k := by
    ext r
    rw [mem_setOf_eq, node_sm]
    fin_cases k <;> simp <;> revert r <;> decide
  refine (trace_nodes k 0 2).trans ?_
  change convexHull ℝ (node '' {r | (∃ j, layout k j = r) ∧ node r ∈ segment ℝ s m}) = _
  rw [eq]
  fin_cases k <;> simp [image_insert_eq, convexHull_pair, node_outer.1, node_outer.2.2.1, node_outer.2.2.2]

#print axioms base_range
#print axioms independent
#print axioms side_extreme
#print axioms trace_extreme
#print axioms trace_si
#print axioms trace_im
#print axioms trace_sm

end
end PolyHex.HalfTemplate
