import HalfTemplateNodes

/-!
# Exact outer edges of the reference subdivision

Two sides of the triangle are single mesh edges. The third side has
two mesh edges whose only common point is its midpoint. No other
edge or vertex of the five quadrilaterals lies on the outer circuit.
-/

namespace PolyHex.HalfTemplate
open Cubical Set
noncomputable section

theorem si_vertices : vertices ∩ segment ℝ s i = {s, i} := by
  rw [vertices_eq]
  ext x
  constructor
  · rintro ⟨⟨r, rfl⟩, h⟩
    rcases (node_si r).mp h with rfl | rfl
    · exact Or.inl node_outer.1
    · exact Or.inr node_outer.2.1
  · rintro (rfl | h)
    · exact ⟨⟨0, node_outer.1⟩, left_mem_segment _ _ _⟩
    · rw [mem_singleton_iff] at h
      subst x
      exact ⟨⟨1, node_outer.2.1⟩, right_mem_segment _ _ _⟩

theorem im_vertices : vertices ∩ segment ℝ i m = {i, m} := by
  rw [vertices_eq]
  ext x
  constructor
  · rintro ⟨⟨r, rfl⟩, h⟩
    rcases (node_im r).mp h with rfl | rfl
    · exact Or.inl node_outer.2.1
    · exact Or.inr node_outer.2.2.1
  · rintro (rfl | h)
    · exact ⟨⟨1, node_outer.2.1⟩, left_mem_segment _ _ _⟩
    · rw [mem_singleton_iff] at h
      subst x
      exact ⟨⟨2, node_outer.2.2.1⟩, right_mem_segment _ _ _⟩

theorem sm_vertices : vertices ∩ segment ℝ s m = {s, d, m} := by
  rw [vertices_eq]
  ext x
  constructor
  · rintro ⟨⟨r, rfl⟩, h⟩
    rcases (node_sm r).mp h with rfl | rfl | rfl
    · exact Or.inl node_outer.1
    · exact Or.inr (Or.inr node_outer.2.2.1)
    · exact Or.inr (Or.inl node_outer.2.2.2)
  · simp only [mem_insert_iff, mem_singleton_iff]
    rintro (rfl | rfl | rfl)
    · exact ⟨⟨0, node_outer.1⟩, left_mem_segment _ _ _⟩
    · exact ⟨⟨3, node_outer.2.2.2⟩, openSegment_subset_segment ℝ _ _ between⟩
    · exact ⟨⟨2, node_outer.2.2.1⟩, right_mem_segment _ _ _⟩

theorem split : segment ℝ s m = segment ℝ s d ∪ segment ℝ d m := by
  have atD := openSegment_subset_segment ℝ _ _ between
  have onLine : d ∈ range (AffineMap.lineMap s m : ℝ → X) := by
    rw [segment_eq_image_lineMap] at atD
    exact image_subset_range _ _ atD
  refine Subset.antisymm ?_ (union_subset
    ((convex_segment s m).segment_subset (left_mem_segment ℝ s m) atD)
    ((convex_segment s m).segment_subset atD (right_mem_segment ℝ s m)))
  rw [← insert_endpoints_openSegment]
  refine insert_subset_iff.mpr ⟨Or.inl (left_mem_segment _ _ _), insert_subset_iff.mpr
    ⟨Or.inr (right_mem_segment _ _ _), (openSegment_subset_union s m onLine).trans ?_⟩⟩
  exact insert_subset_iff.mpr ⟨Or.inl (right_mem_segment _ _ _),
    union_subset_union (openSegment_subset_segment _ _ _) (openSegment_subset_segment _ _ _)⟩

theorem split_inter : segment ℝ s d ∩ segment ℝ d m = {d} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.mpr
    ⟨right_mem_segment _ _ _, left_mem_segment _ _ _⟩)
  rintro x ⟨⟨a,b,ha,_,sum,h⟩,⟨c,e,_,he,total,w⟩⟩
  have l : a * 0 + b * 5 = x 1 := congrFun h 1
  have r : c * 5 + e * 10 = x 1 := congrFun w 1
  have az : a = 0 := by linarith only [ha, he, sum, total, l, r]
  rw [az, zero_add] at sum
  rw [az, sum, zero_smul, one_smul, zero_add] at h
  exact h.symm

theorem outer_edges :
    edge 1 0 = segment ℝ s i ∧ edge 2 0 = segment ℝ i m ∧
    edge 3 0 = segment ℝ m d ∧ edge 4 0 = segment ℝ d s :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem split_edges : segment ℝ s m = edge 4 0 ∪ edge 3 0 := by
  rw [outer_edges.2.2.2, outer_edges.2.2.1, segment_symm ℝ d s, segment_symm ℝ m d]
  exact split

def boundary : Set X := segment ℝ s i ∪ segment ℝ i m ∪ segment ℝ s m

theorem boundary_eq : boundary = edge 1 0 ∪ edge 2 0 ∪ edge 3 0 ∪ edge 4 0 := by
  rw [boundary, outer_edges.1, outer_edges.2.1, split_edges, union_comm (edge 4 0), ← union_assoc]

theorem node_boundary (r : Fin 8) : node r ∈ boundary ↔ r < 4 := by
  simp only [boundary, mem_union, node_si, node_im, node_sm]
  exact (by decide : ∀ r : Fin 8,
    (((r = 0 ∨ r = 1) ∨ (r = 1 ∨ r = 2)) ∨ (r = 0 ∨ r = 2 ∨ r = 3)) ↔ r < 4) r

theorem boundary_edges (k : Fin 5) (j : Fin 4) :
    edge k j ⊆ boundary ↔ k ≠ 0 ∧ j = 0 := by
  constructor
  · intro h
    have a : (quad k).v j ∈ boundary := h (left_mem_segment _ _ _)
    have b : (quad k).v (j+1) ∈ boundary := h (right_mem_segment _ _ _)
    rw [corner, node_boundary] at a b
    exact (by decide : ∀ k j, layout k j < 4 → layout k (j+1) < 4 → k ≠ 0 ∧ j = 0) k j a b
  · rintro ⟨hk, rfl⟩
    rw [boundary_eq]
    intro x hx
    rcases (by decide : ∀ k : Fin 5, k ≠ 0 → k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) k hk with
      rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem boundary_vertices : vertices ∩ boundary = {s, i, m, d} := by
  rw [boundary, inter_union_distrib_left, inter_union_distrib_left,
    si_vertices, im_vertices, sm_vertices]
  ext x
  simp only [mem_union, mem_insert_iff, mem_singleton_iff]
  tauto

#print axioms si_vertices
#print axioms im_vertices
#print axioms sm_vertices
#print axioms split
#print axioms split_inter
#print axioms outer_edges
#print axioms split_edges
#print axioms boundary_eq
#print axioms boundary_edges
#print axioms boundary_vertices

end
end PolyHex.HalfTemplate
