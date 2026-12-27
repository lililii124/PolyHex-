import MirrorTetRings
import WeightedTransport

/-!
# Reflection of the four ordered face templates

On the two faces through the vertical edge, the split point in the
normalized template is exactly the midpoint m. On both halves its
weight is one. The reflection has denominator one at all points.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
open Projection (linearLift linear_image D F)
noncomputable section

private theorem flip_den (x : X) : D (linearLift flatFlip).toLinearMap x = 1 := by
  change D (Projection.block flatFlip.toLinearMap 0 0 1) x = _
  simp [Projection.denominator_block]

private theorem weight_flip (w : Fin 3 → ℝ) (t : Fin 3 → X) (a : Fin 3) :
    w a * D (linearLift flatFlip).toLinearMap (t a) = 1 * w a := by
  rw [flip_den,mul_one,one_mul]

private theorem flip_map {a b : Fin 3 → X} (e : ∀ r, flatFlip (a r) = b r) (r) :
    F (linearLift flatFlip).toLinearMap (a r) = b r := by
  rw [linear_image,e]

private theorem half_flip {a b : Fin 3 → X} {w : Fin 3 → ℝ} (ha : AffineIndependent ℝ a)
    (hb : AffineIndependent ℝ b) (hw : ∀ r, 0 < w r) (e : ∀ r, flatFlip (a r) = b r) (t) :
    flatFlip '' ((WeightedHalf.net ha hw).g t).body = ((WeightedHalf.net hb hw).g t).body := by
  rw [← linear_image]
  exact WeightedHalf.net_map ha hw hb hw (fun r => (flip_den (a r)).symm ▸ one_pos)
    (flip_map e) one_pos (weight_flip w a) t

private theorem half_same {a b : Fin 3 → X} {w z : Fin 3 → ℝ} (ha : AffineIndependent ℝ a)
    (hb : AffineIndependent ℝ b) (hw : ∀ r, 0 < w r) (hz : ∀ r, 0 < z r)
    (e : a = b) (f : w = z) (t) :
    ((WeightedHalf.net ha hw).g t).body = ((WeightedHalf.net hb hz).g t).body := by
  subst b
  subst z
  rfl

private theorem full_same {a b : Fin 3 → X} {w : Fin 3 → ℝ} (ha : AffineIndependent ℝ a)
    (hb : AffineIndependent ℝ b) (hw : ∀ r, 0 < w r) (e : a = b) (t) :
    ((WeightedTriangle.net ha hw).g t).body = ((WeightedTriangle.net hb hw).g t).body := by
  subst b
  rfl

theorem source_median (a : ℝ) :
    WeightedTriangle.cut u v (unitWeights a 1) (unitWeights a 2) = m := by
  change (1 / (1+1) : ℝ) • u + (1 / (1+1) : ℝ) • v = m
  rw [one_add_one_eq_two]
  exact m_mean

theorem part_two (a : ℝ) :
    WeightedTriangle.part (source 2) (unitWeights a) false = face 1 := by
  funext r
  fin_cases r
  · rfl
  · rfl
  · exact source_median a

theorem part_three (a : ℝ) :
    WeightedTriangle.part (source 3) (unitWeights a) false = face 2 := by
  funext r
  fin_cases r
  · rfl
  · rfl
  · exact source_median a

theorem part_two_flip (a : ℝ) (r : Fin 3) :
    flatFlip (face 1 r) = WeightedTriangle.part (source 2) (unitWeights a) true r := by
  fin_cases r
  · exact flip_i
  · exact flip_u
  · exact flip_m.trans (source_median a).symm

theorem part_three_flip (a : ℝ) (r : Fin 3) :
    flatFlip (face 2 r) = WeightedTriangle.part (source 3) (unitWeights a) true r := by
  fin_cases r
  · exact flip_j
  · exact flip_u
  · exact flip_m.trans (source_median a).symm

theorem part_one_flip (r : Fin 3) : flatFlip (face 0 r) = source 1 r := by
  fin_cases r
  · exact flip_u
  · exact flip_i
  · exact flip_j

variable {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)

theorem display_zero (t : WeightedTriangle.Index) :
    display (top hs) false 0 t = ((sourceNet hs 0).g t).body :=
  full_same (face_indep 0) (source_indep 0) (unitWeights_pos (hs 0))
    (face_zero.trans source_zero.symm) t

theorem display_one (t : WeightedTriangle.Index) :
    display (top hs) true 0 t = ((sourceNet hs 1).g t).body := by
  let hw := unitWeights_pos (hs 0)
  change flatFlip '' ((WeightedTriangle.net (face_indep 0) hw).g t).body =
    ((WeightedTriangle.net (source_indep 1) hw).g t).body
  rw [← linear_image]
  exact WeightedTriangle.net_map (face_indep 0) hw (source_indep 1) hw
    (fun r => (flip_den (face 0 r)).symm ▸ one_pos) (flip_map part_one_flip) one_pos
    (weight_flip (unitWeights (s 0)) (face 0)) t

private theorem half_other {a b : Fin 3 → X} {w z : Fin 3 → ℝ} (ha : AffineIndependent ℝ a)
    (hb : AffineIndependent ℝ b) (hw : ∀ r, 0 < w r) (hz : ∀ r, 0 < z r)
    (e : ∀ r, flatFlip (a r) = b r) (f : w = z) (t) :
    flatFlip '' ((WeightedHalf.net ha hw).g t).body = ((WeightedHalf.net hb hz).g t).body := by
  subst z
  exact half_flip ha hb hw e t

theorem display_two (b : Bool) (t : Fin 5) :
    display (top hs) b 1 t = ((sourceNet hs 2).g ⟨b,t⟩).body := by
  let hw := unitWeights_pos (hs 1)
  have hi := WeightedTriangle.part_indep (source_indep 2) hw b
  have hw' := WeightedTriangle.weights_pos hw b
  cases b
  · exact half_same (face_indep 1) hi hw hw' (part_two (s 1)).symm
      (unit_halves (s 1) false).symm t
  · exact half_other (face_indep 1) hi hw hw' (part_two_flip (s 1))
      (unit_halves (s 1) true).symm t

theorem display_three (b : Bool) (t : Fin 5) :
    display (top hs) b 2 t = ((sourceNet hs 3).g ⟨b,t⟩).body := by
  let hw := unitWeights_pos (hs 2)
  have hi := WeightedTriangle.part_indep (source_indep 3) hw b
  have hw' := WeightedTriangle.weights_pos hw b
  cases b
  · exact half_same (face_indep 2) hi hw hw' (part_three (s 2)).symm
      (unit_halves (s 2) false).symm t
  · exact half_other (face_indep 2) hi hw hw' (part_three_flip (s 2))
      (unit_halves (s 2) true).symm t

#print axioms source_median
#print axioms part_two
#print axioms part_three
#print axioms part_two_flip
#print axioms part_three_flip
#print axioms part_one_flip
#print axioms display_zero
#print axioms display_one
#print axioms display_two
#print axioms display_three

end
end PolyHex.MirrorTet
