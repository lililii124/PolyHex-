import MirrorTetHull

/-!
# Projective placement of the reflection tetrahedron

The direct map assigns the four prescribed weights to the target
vertices. Its inverse normalizes a target tetrahedron by reciprocal
weights. The midpoint formula records the image of a template split.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
open Projection (H F D PositiveOn)
noncomputable section

variable (p : Fin 4 → X) (hp : AffineIndependent ℝ p)
  (w : Fin 4 → ℝ) (hw : ∀ k, 0 < w k)

def chart : H ≃ₗ[ℝ] H := Frame.tetraMap vertices p indep hp w hw

theorem chart_realizes :
    Frame.Realizes (chart p hp w hw).toLinearMap vertices p w :=
  Frame.tetrahedron vertices p indep hp w hw

theorem inverse_realizes :
    Frame.Realizes (chart p hp w hw).symm.toLinearMap p vertices (fun k => (w k)⁻¹) :=
  (chart_realizes p hp w hw).inverse

theorem chart_positive :
    PositiveOn (chart p hp w hw).toLinearMap (flat '' solid P) := by
  rw [solid_eq]
  exact (chart_realizes p hp w hw).positive

theorem chart_image :
    F (chart p hp w hw).toLinearMap '' (flat '' solid P) = Tet p := by
  rw [solid_eq]
  exact (chart_realizes p hp w hw).hull

theorem chart_face (S : Set (Fin 4)) :
    F (chart p hp w hw).toLinearMap '' convexHull ℝ (vertices '' S) = convexHull ℝ (p '' S) := by
  have h := chart_realizes p hp w hw
  have pos : PositiveOn (chart p hp w hw).toLinearMap (vertices '' S) := by
    rintro _ ⟨k,_,rfl⟩
    rw [h.denominators]
    exact hw k
  rw [Projection.image_convexHull pos,image_image]
  exact congrArg (convexHull ℝ) (image_congr (fun k _ => h.vertices k))

theorem chart_mean (a b : Fin 4) :
    F (chart p hp w hw).toLinearMap
        ((1/2 : ℝ) • vertices a + (1/2 : ℝ) • vertices b) =
      (w a / (w a + w b)) • p a + (w b / (w a + w b)) • p b := by
  have h := chart_realizes p hp w hw
  have pos (k : Fin 4) : 0 < D (chart p hp w hw).toLinearMap (vertices k) := by
    rw [h.denominators]
    exact hw k
  have nz : (1/2 : ℝ) ≠ 0 := by norm_num
  rw [Projection.image_mix (pos a) (pos b) (by norm_num : (1/2 : ℝ) + 1/2 = 1),
    h.vertices,h.vertices,h.denominators,h.denominators,← mul_add,
    mul_div_mul_left _ _ nz,mul_div_mul_left _ _ nz]

theorem chart_m :
    F (chart p hp w hw).toLinearMap m =
      (w 2 / (w 2 + w 3)) • p 2 + (w 3 / (w 2 + w 3)) • p 3 := by
  rw [← m_mean]
  exact chart_mean p hp w hw 2 3

theorem chart_rational (rp : ∀ k, RationalPoint (p k)) (rw : Rational.Coords w) :
    Rational.RationalMap (chart p hp w hw).toLinearMap ∧
      Rational.RationalMap (chart p hp w hw).symm.toLinearMap :=
  Rational.tetrahedron indep hp rational rp rw hw

theorem chart_point_rational (rp : ∀ k, RationalPoint (p k)) (rw : Rational.Coords w)
    {x : X} (rx : RationalPoint x) :
    RationalPoint (F (chart p hp w hw).toLinearMap x) :=
  (Rational.projective (chart_rational p hp w hw rp rw).1 rx).2

#print axioms chart
#print axioms chart_realizes
#print axioms inverse_realizes
#print axioms chart_positive
#print axioms chart_image
#print axioms chart_face
#print axioms chart_mean
#print axioms chart_m
#print axioms chart_rational
#print axioms chart_point_rational

end
end PolyHex.MirrorTet
