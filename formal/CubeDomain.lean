import CubeSides

/-!
  The closed unit cube is a solid compact connected three-manifold with
  boundary. Reflect the coordinates that attain their upper bound at the
  chart center. Locally only the lower bounds then matter. Two coordinate
  differences and the minimum of all three coordinates flatten this octant
  into a half-space, with an explicit continuous inverse.
-/

namespace PolyHex.CubeExample
open Cubical Set
noncomputable section

private def reflectAxes (x z : X) : X :=
  fun i => if x i = 1 then 1 - z i else z i

private theorem reflect_twice (x : X) : Function.Involutive (reflectAxes x) := by
  intro z
  funext i
  unfold reflectAxes
  by_cases h : x i = 1 <;> simp only [h, if_true, if_false, sub_sub_cancel]

private theorem reflect_continuous (x : X) : Continuous (reflectAxes x) := by
  apply continuous_pi
  intro i
  by_cases h : x i = 1
  · simp only [reflectAxes, if_pos h]
    exact continuous_const.sub (continuous_apply i)
  · simp only [reflectAxes, if_neg h]
    exact continuous_apply i

private def reflection (x : X) : X ≃ₜ X where
  toFun := reflectAxes x
  invFun := reflectAxes x
  left_inv := reflect_twice x
  right_inv := reflect_twice x
  continuous_toFun := reflect_continuous x
  continuous_invFun := reflect_continuous x

private theorem reflect_mem (x : X) {z : X} (hz : z ∈ cube) : reflectAxes x z ∈ cube := by
  have h (i : Fin 3) : 0 ≤ reflectAxes x z i ∧ reflectAxes x z i ≤ 1 := by
    have h0 : 0 ≤ z i := hz.1 i
    have h1 : z i ≤ 1 := hz.2 i
    unfold reflectAxes
    split
    · exact ⟨sub_nonneg.mpr h1, sub_le_self _ h0⟩
    · exact ⟨h0,h1⟩
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private def patch (x : X) : Set X := ⋂ i, {z | reflectAxes x z i < 1}

private theorem patch_open (x : X) : IsOpen (patch x) := by
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_lt ((continuous_apply i).comp (reflect_continuous x)) continuous_const

private theorem center_in_patch {x : X} (hx : x ∈ cube) : x ∈ patch x := by
  apply mem_iInter.mpr
  intro i
  change reflectAxes x x i < 1
  by_cases h : x i = 1
  · simp only [reflectAxes, h, if_true, sub_self, zero_lt_one]
  · rw [reflectAxes, if_neg h]
    exact lt_of_le_of_ne (hx.2 i) h

private theorem local_cube {x z : X} (hz : z ∈ patch x) :
    z ∈ cube ↔ ∀ i, 0 ≤ reflectAxes x z i := by
  constructor
  · exact fun h i => (reflect_mem x h).1 i
  · intro h
    have hu : reflectAxes x z ∈ cube :=
      ⟨h, fun i => le_of_lt (show reflectAxes x z i < 1 from mem_iInter.mp hz i)⟩
    exact (reflect_twice x z) ▸ reflect_mem x hu

private def flatten (z : X) : X :=
  ![z 0 - z 2, z 1 - z 2, min (min (z 0) (z 1)) (z 2)]

private def offset (u : X) : ℝ := u 2 - min (min (u 0) (u 1)) 0

private def unflatten (u : X) : X :=
  ![u 0 + offset u, u 1 + offset u, offset u]

private theorem offset_flatten (z : X) : offset (flatten z) = z 2 := by
  change min (min (z 0) (z 1)) (z 2) - min (min (z 0 - z 2) (z 1 - z 2)) 0 = z 2
  have h := min_sub_sub_right (min (z 0) (z 1)) (z 2) (z 2)
  rw [sub_self] at h
  rw [min_sub_sub_right, h, sub_sub_cancel]

private theorem unflatten_flatten (z : X) : unflatten (flatten z) = z := by
  funext i
  fin_cases i
  · change z 0 - z 2 + offset (flatten z) = z 0
    rw [offset_flatten, sub_add_cancel]
  · change z 1 - z 2 + offset (flatten z) = z 1
    rw [offset_flatten, sub_add_cancel]
  · exact offset_flatten z

private theorem flatten_unflatten (u : X) : flatten (unflatten u) = u := by
  funext i
  fin_cases i
  · exact add_sub_cancel_right (u 0) (offset u)
  · exact add_sub_cancel_right (u 1) (offset u)
  · change min (min (u 0 + offset u) (u 1 + offset u)) (offset u) = u 2
    have h := min_add_add_right (min (u 0) (u 1)) 0 (offset u)
    rw [zero_add] at h
    rw [min_add_add_right, h, offset]
    exact add_sub_cancel _ _

private theorem coord_continuous (i : Fin 3) : Continuous (fun x : X => x i) :=
  continuous_apply i

/-- An ambient homeomorphism taking the closed positive octant to the closed half-space. -/
def octantChart : X ≃ₜ X where
  toFun := flatten
  invFun := unflatten
  left_inv := unflatten_flatten
  right_inv := flatten_unflatten
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (coord_continuous 0).sub (coord_continuous 2)
    · exact (coord_continuous 1).sub (coord_continuous 2)
    · exact ((coord_continuous 0).min (coord_continuous 1)).min (coord_continuous 2)
  continuous_invFun := by
    have h : Continuous offset := (coord_continuous 2).sub
      (((coord_continuous 0).min (coord_continuous 1)).min continuous_const)
    apply continuous_pi
    intro i
    fin_cases i
    · exact (coord_continuous 0).add h
    · exact (coord_continuous 1).add h
    · exact h

theorem octant_iff (z : X) : octantChart z ∈ Prescribed.HalfSpace ↔ ∀ i, 0 ≤ z i := by
  change 0 ≤ min (min (z 0) (z 1)) (z 2) ↔ _
  rw [le_min_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h0,h1⟩,h2⟩ i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · exact fun h => ⟨⟨h 0,h 1⟩,h 2⟩

/-- Every point, including an edge or vertex, uses the same octant chart after
    a coordinate reflection chosen at that point. -/
theorem cube_manifold : Prescribed.Manifold cube := by
  intro x hx
  let e := (reflection x).trans octantChart
  refine ⟨patch x, e '' patch x, patch_open x, e.isOpenMap _ (patch_open x),
    center_in_patch hx, ⟨?_⟩⟩
  apply Homeomorph.subtype e
  intro z
  change z ∈ patch x ∩ cube ↔ e z ∈ (e '' patch x) ∩ Prescribed.HalfSpace
  rw [mem_inter_iff, mem_inter_iff, e.injective.mem_set_image]
  have h : e z ∈ Prescribed.HalfSpace ↔ ∀ i, 0 ≤ reflectAxes x z i :=
    octant_iff (reflectAxes x z)
  rw [h]
  exact and_congr_right fun hz => local_cube hz

/-- Segments from the center approach every point of the closed cube from inside. -/
theorem cube_solid : closure (interior cube) = cube := by
  apply Subset.antisymm (closure_minimal interior_subset cube_closed)
  intro x hx
  have hs := cube_convex.openSegment_interior_closure_subset_interior
    center_interior (subset_closure hx)
  exact closure_mono hs (segment_subset_closure_openSegment (right_mem_segment ℝ _ _))

theorem domain : Prescribed.Domain cube where
  compact := isCompact_Icc
  connected := cube_convex.isConnected ⟨_, interior_subset center_interior⟩
  solid := cube_solid
  manifold := cube_manifold

#print axioms octantChart
#print axioms octant_iff
#print axioms cube_manifold
#print axioms cube_solid
#print axioms domain

end
end PolyHex.CubeExample
