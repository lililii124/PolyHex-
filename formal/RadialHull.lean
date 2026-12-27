import ReflectionSpace
import Projection

/-!
# The two cuts in reflection coordinates

The first cut is a homothety. The second lies on the mirror and has
positive projective denominator on the entire upper half-space.
-/
namespace PolyHex.Reflection
open Set Cubical
noncomputable section
variable {ι : Type*} (P : Supports ι)

theorem flat_convexHull (S : Set Point) :
    flat '' convexHull ℝ S = convexHull ℝ (flat '' S) :=
  flat.toLinearMap.image_convexHull S

theorem q_center (v : Point) :
    q P v = (0,P.η) + (1/2 : ℝ) • (v - (0,P.η)) := by
  apply Prod.ext
  · change (1/2 : ℝ) • v.1 = 0 + (1/2 : ℝ) • (v.1 - 0)
    rw [zero_add,sub_zero]
  · rfl

theorem q_hull (S : Set Point) :
    q P '' convexHull ℝ S = convexHull ℝ (q P '' S) := by
  have eq : q P = (AffineMap.homothety ((0,P.η) : Point) (1/2 : ℝ) : Point → Point) := by
    funext v
    rw [q_center,add_comm]
    rfl
  rw [eq,AffineMap.image_convexHull]

theorem radial_ratio {v : Point} (up : 0 ≤ v.2) :
    0 < 2 * k₀ P v ∧ 2 * k₀ P v < 1 := by
  have den : 0 < 3 * P.η + v.2 := by linarith only [P.pos,up]
  unfold k₀
  refine ⟨mul_pos (by norm_num) (div_pos P.pos den),?_⟩
  rw [← mul_div_assoc,div_lt_one den]
  linarith only [P.pos,up]

theorem r_center {v : Point} (up : 0 ≤ v.2) :
    (r P v,(0 : ℝ)) = (0,-P.η) + (2 * k₀ P v) • (q P v - (0,-P.η)) := by
  rw [← r_eq P up,(q_eq P v).2]
  apply Prod.ext
  · change k₀ P v • v.1 = 0 + (2 * k₀ P v) • ((1/2 : ℝ) • v.1 - 0)
    rw [zero_add,sub_zero,smul_smul,show 2 * k₀ P v * (1/2) = k₀ P v by ring]
  · change -P.η + k₀ P v * (v.2 - -3*P.η) =
      -P.η + (2 * k₀ P v) * (-P.η + (1/2) * (v.2 - -3*P.η) - -P.η)
    ring

private def zeroHeight : Point →ₗ[ℝ] Point where
  toFun v := (v.1,0)
  map_add' v w := by simp
  map_smul' a v := by simp

def rBlock : Projection.Hom :=
  Projection.block (P.η • (flat.toLinearMap.comp (zeroHeight.comp flat.symm.toLinearMap)))
    0 (LinearMap.proj (2 : Fin 3)) (3 * P.η)

theorem rBlock_den (v : Point) :
    Projection.D (rBlock P) (flat v) = v.2 + 3 * P.η := by
  rw [rBlock,Projection.denominator_block]
  rfl

theorem rBlock_flat (v : Point) :
    Projection.F (rBlock P) (flat v) = flat (r P v,0) := by
  rw [rBlock,Projection.image_block,add_zero]
  change (v.2 + 3 * P.η)⁻¹ • (P.η • flat (zeroHeight (flat.symm (flat v)))) = _
  rw [flat.symm_apply_apply,← map_smul,← map_smul]
  apply congrArg flat
  rw [smul_smul]
  apply Prod.ext
  · change ((v.2 + 3 * P.η)⁻¹ * P.η) • v.1 = (P.η / (3 * P.η + v.2)) • v.1
    rw [div_eq_inv_mul,add_comm v.2]
  · exact smul_zero _

theorem flat_r_image (S : Set Point) :
    flat '' ((fun v => (r P v,(0 : ℝ))) '' S) = Projection.F (rBlock P) '' (flat '' S) := by
  rw [image_image,image_image]
  exact image_congr (fun v _ => (rBlock_flat P v).symm)

theorem r_hull {S : Set Point} (up : ∀ v ∈ S, 0 ≤ v.2) :
    (fun v => (r P v,(0 : ℝ))) '' convexHull ℝ S =
      convexHull ℝ ((fun v => (r P v,(0 : ℝ))) '' S) := by
  have pos : Projection.PositiveOn (rBlock P) (flat '' S) := by
    rintro _ ⟨v,hv,rfl⟩
    rw [rBlock_den]
    linarith only [P.pos,up v hv]
  apply flat.injective.image_injective
  rw [flat_r_image,flat_convexHull,Projection.image_convexHull pos,flat_convexHull,flat_r_image]

#print axioms flat_convexHull
#print axioms q_center
#print axioms q_hull
#print axioms radial_ratio
#print axioms r_center
#print axioms rBlock
#print axioms rBlock_den
#print axioms rBlock_flat
#print axioms flat_r_image
#print axioms r_hull

end
end PolyHex.Reflection
