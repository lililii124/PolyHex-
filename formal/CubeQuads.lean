import CubeSides

/-!
# The six prescribed quadrangles of the real unit cube

Each row follows the sides of a square. Coordinate projection onto its
supporting plane sends all eight cube corners to the four entries in that
row and fixes the whole square. This proves equality of the prescribed
convex hull with the entire coordinate side.
-/

namespace PolyHex.CubeExample
open Cubical Set
noncomputable section

def cycle : Fin 6 → Fin 4 → Corner :=
  ![![(false,false,false), (false,true,false), (false,true,true), (false,false,true)],
    ![(true,false,false), (true,true,false), (true,true,true), (true,false,true)],
    ![(false,false,false), (true,false,false), (true,false,true), (false,false,true)],
    ![(false,true,false), (true,true,false), (true,true,true), (false,true,true)],
    ![(false,false,false), (true,false,false), (true,true,false), (false,true,false)],
    ![(false,false,true), (true,false,true), (true,true,true), (false,true,true)]]

theorem cycle_injective (f : Fin 6) : Function.Injective (cycle f) := by
  intro i j
  exact (by decide : ∀ f : Fin 6, ∀ i j, cycle f i = cycle f j → i = j) f i j

theorem cycle_adj : ∀ f : Fin 6, ∀ j : Fin 4, Adj (cycle f j) (cycle f (j+1)) := by
  decide

theorem cycle_side : ∀ f : Fin 6, ∀ j : Fin 4, coords (cycle f j) (axis f) = high f := by
  decide

private theorem pair_coords : ∀ f : Fin 6, ∀ k : Fin 3,
    (coords (cycle f 0) k = coords (cycle f 1) k ∧
      coords (cycle f 2) k = coords (cycle f 3) k) ∨
    (coords (cycle f 0) k = coords (cycle f 3) k ∧
      coords (cycle f 2) k = coords (cycle f 1) k) := by
  decide

private theorem diagonal_sum (f : Fin 6) :
    corner (cycle f 0) + corner (cycle f 2) = corner (cycle f 1) + corner (cycle f 3) := by
  funext k
  simp only [Pi.add_apply, corner]
  rcases pair_coords f k with ⟨h, g⟩ | ⟨h, g⟩
  · rw [h, g]
  · rw [h, g, add_comm]

private theorem diagonal_meet (f : Fin 6) :
    (openSegment ℝ (corner (cycle f 0)) (corner (cycle f 2)) ∩
     openSegment ℝ (corner (cycle f 1)) (corner (cycle f 3))).Nonempty := by
  have p : (0 : ℝ) < 2⁻¹ := inv_pos.mpr two_pos
  have one : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by ring
  refine ⟨_, ⟨_, _, p, p, one, rfl⟩, ⟨_, _, p, p, one, ?_⟩⟩
  rw [← smul_add, ← smul_add, diagonal_sum]

private theorem hull_cube (f : Fin 6) :
    convexHull ℝ (range (corner ∘ cycle f)) ⊆ cube := by
  apply convexHull_min _ cube_convex
  rintro _ ⟨j,rfl⟩
  exact corner_mem (cycle f j)

private theorem in_hull (f : Fin 6) (j : Fin 4) :
    corner (cycle f j) ∈ convexHull ℝ (range (corner ∘ cycle f)) :=
  subset_convexHull ℝ _ ⟨j,rfl⟩

def quad (f : Fin 6) : Prescribed.Quad where
  v := corner ∘ cycle f
  inj := corner_injective.comp (cycle_injective f)
  diagonals := diagonal_meet f
  corners := fun j => isExtreme_singleton.mp
    ((isExtreme_singleton.mpr (corner_extreme (cycle f j))).mono
      (hull_cube f) (singleton_subset_iff.mpr (in_hull f j)))
  sides := fun j => (adj_extreme (cycle_adj f j)).2.mono (hull_cube f)
    ((convex_convexHull ℝ _).segment_subset (in_hull f j) (in_hull f (j+1)))

theorem quad_v (f : Fin 6) (j : Fin 4) : (quad f).v j = corner (cycle f j) := rfl

private def project (f : Fin 6) (x : X) : X := fun k => if k = axis f then val (high f) else x k

private theorem project_table : ∀ f : Fin 6, ∀ u : Corner, ∃ j : Fin 4, ∀ k : Fin 3,
    coords (cycle f j) k = if k = axis f then high f else coords u k := by
  decide

private theorem project_corner (f : Fin 6) (u : Corner) :
    project f (corner u) ∈ (quad f).body := by
  obtain ⟨j, hj⟩ := project_table f u
  have eq : project f (corner u) = corner (cycle f j) := by
    funext k
    simp only [project, corner, hj k]
    split <;> rfl
  rw [eq]
  exact in_hull f j

private theorem project_mix (f : Fin 6) (x y : X) (a b : ℝ) (sum : a + b = 1) :
    project f (a • x + b • y) = a • project f x + b • project f y := by
  funext k
  by_cases h : k = axis f
  · simp only [project, if_pos h, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ← add_mul, sum, one_mul]
  · simp only [project, if_neg h, Pi.add_apply, Pi.smul_apply]

private theorem project_cube (f : Fin 6) : cube ⊆ project f ⁻¹' (quad f).body := by
  rw [cube_hull]
  apply convexHull_min
  · rintro _ ⟨u,rfl⟩
    exact project_corner f u
  · intro x hx y hy a b ha hb sum
    change project f (a • x + b • y) ∈ (quad f).body
    rw [project_mix f x y a b sum]
    exact (convex_convexHull ℝ _) hx hy ha hb sum

private theorem side_cv (f : Fin 6) : Convex ℝ (side f) := by
  intro x hx y hy a b ha hb sum
  refine ⟨cube_convex hx.1 hy.1 ha hb sum, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, ← add_mul, sum, one_mul]

theorem quad_body (f : Fin 6) : (quad f).body = side f := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ (side_cv f)
    rintro _ ⟨j,rfl⟩
    exact ⟨corner_mem (cycle f j), congrArg val (cycle_side f j)⟩
  · intro x hx
    have fixed : project f x = x := by
      funext k
      by_cases h : k = axis f
      · rw [h]
        exact (if_pos rfl).trans hx.2.symm
      · exact if_neg h
    exact fixed ▸ (show project f x ∈ (quad f).body from project_cube f hx.1)

#print axioms cycle_injective
#print axioms cycle_adj
#print axioms cycle_side
#print axioms quad
#print axioms quad_v
#print axioms quad_body

end
end PolyHex.CubeExample
