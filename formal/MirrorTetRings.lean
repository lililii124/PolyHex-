import MirrorTetTemplates

/-!
# Seams of the twenty upper panels

The full mixed face contributes ten quadrilaterals and bisects ij.
Each half face contributes five quadrilaterals and its own cut on
the median. All three edges from u stay whole on both incident pieces.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed
noncomputable section

def cuts (s : Fin 3 → ℝ) : Fin 3 → X :=
  ![WeightedTriangle.split (face 0) (unitWeights (s 0)),
    WeightedHalf.mid (face 1) (unitWeights (s 1)),
    WeightedHalf.mid (face 2) (unitWeights (s 2))]

variable {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)

theorem cuts_zero (s : Fin 3 → ℝ) : cuts s 0 = WeightedTriangle.cut i j 1 1 := rfl

theorem cuts_one (s : Fin 3 → ℝ) : cuts s 1 = WeightedTriangle.cut i m (s 1) 1 := by
  change WeightedHalf.mid (face 1) (unitWeights (s 1)) = _
  rw [WeightedHalf.mid_eq]
  rfl

theorem cuts_two (s : Fin 3 → ℝ) : cuts s 2 = WeightedTriangle.cut j m (s 2) 1 := by
  change WeightedHalf.mid (face 2) (unitWeights (s 2)) = _
  rw [WeightedHalf.mid_eq]
  rfl

include hs in
theorem cuts_inside (k : Fin 3) :
    cuts s k ∈ openSegment ℝ (tip k false) (tip k true) := by
  fin_cases k
  · exact WeightedTriangle.cut_between i j one_pos one_pos
  · change cuts s 1 ∈ _
    rw [cuts_one]
    exact WeightedTriangle.cut_between i m (hs 1) one_pos
  · change cuts s 2 ∈ _
    rw [cuts_two]
    exact WeightedTriangle.cut_between j m (hs 2) one_pos

theorem top_side (k : Fin 3) (b : Bool) : (top hs k).Edge u (tip k b) := by
  fin_cases k <;> cases b
  · exact WeightedTriangle.side (face_indep 0) (unitWeights_pos (hs 0)) false
  · exact WeightedTriangle.side (face_indep 0) (unitWeights_pos (hs 0)) true
  · apply QuadNet.Edge.symm
    exact WeightedHalf.edge_si (face_indep 1) (unitWeights_pos (hs 1))
  · exact WeightedHalf.edge_im (face_indep 1) (unitWeights_pos (hs 1))
  · apply QuadNet.Edge.symm
    exact WeightedHalf.edge_si (face_indep 2) (unitWeights_pos (hs 2))
  · exact WeightedHalf.edge_im (face_indep 2) (unitWeights_pos (hs 2))

theorem top_trace (k : Fin 3) (b : Bool) : (top hs k).Edge (tip k b) (cuts s k) := by
  fin_cases k <;> cases b
  · exact WeightedTriangle.half_edge (face_indep 0) (unitWeights_pos (hs 0)) false
  · exact WeightedTriangle.half_edge (face_indep 0) (unitWeights_pos (hs 0)) true
  · exact WeightedHalf.edge_sd (face_indep 1) (unitWeights_pos (hs 1))
  · apply QuadNet.Edge.symm
    exact WeightedHalf.edge_dm (face_indep 1) (unitWeights_pos (hs 1))
  · exact WeightedHalf.edge_sd (face_indep 2) (unitWeights_pos (hs 2))
  · apply QuadNet.Edge.symm
    exact WeightedHalf.edge_dm (face_indep 2) (unitWeights_pos (hs 2))

def standardPanels : Reflection.Panels P (Σ k, pieces k) (Fin 3 × Bool) :=
  panels (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs)

#print axioms cuts_zero
#print axioms cuts_one
#print axioms cuts_two
#print axioms cuts_inside
#print axioms top_side
#print axioms top_trace
#print axioms standardPanels

end
end PolyHex.MirrorTet
