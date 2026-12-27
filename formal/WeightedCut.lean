import Rational
import Projection

/-!
# Splitting the common edge in physical coordinates

The new point is independent of the singleton vertex. Transport
multiplies each weight by the denominator at its own endpoint.
-/
namespace PolyHex.WeightedTriangle
open Set Cubical Prescribed Rational
open Projection (Hom F D)
noncomputable section

def cut (x y : X) (a b : ℝ) : X := (a / (a+b)) • x + (b / (a+b)) • y

variable {x y : X} {a b r s c : ℝ}

theorem cut_sum (ha : 0 < a) (hb : 0 < b) :
    a / (a+b) + b / (a+b) = 1 := by
  rw [← add_div,div_self (add_pos ha hb).ne']

theorem cut_between (x y : X) (ha : 0 < a) (hb : 0 < b) :
    cut x y a b ∈ openSegment ℝ x y :=
  ⟨_,_,div_pos ha (add_pos ha hb),div_pos hb (add_pos ha hb),cut_sum ha hb,rfl⟩

theorem cut_symm (x y : X) (a b : ℝ) : cut x y a b = cut y x b a := by
  unfold cut
  rw [add_comm a b,add_comm]

theorem cut_scale (x y : X) (a b : ℝ) (hc : 0 < c) :
    cut x y (c*a) (c*b) = cut x y a b := by
  unfold cut
  rw [← mul_add,mul_div_mul_left _ _ hc.ne',mul_div_mul_left _ _ hc.ne']

theorem cut_rat (hx : RationalPoint x) (hy : RationalPoint y)
    (ha : Scalar a) (hb : Scalar b) : RationalPoint (cut x y a b) := by
  intro u
  exact ((ha.div (ha.add hb)).mul (hx u)).add ((hb.div (ha.add hb)).mul (hy u))

theorem cut_denominator (M : Hom) (x y : X) (ha : 0 < a) (hb : 0 < b) :
    (a+b) * D M (cut x y a b) = a * D M x + b * D M y := by
  unfold cut
  rw [Projection.denominator_mix M x y (cut_sum ha hb),mul_add,← mul_assoc,← mul_assoc _ (b / _),
    mul_div_cancel₀ _ (add_pos ha hb).ne',mul_div_cancel₀ _ (add_pos ha hb).ne']

theorem cut_image {M : Hom} (hx : 0 < D M x) (hy : 0 < D M y)
    (ha : 0 < a) (hb : 0 < b) :
    F M (cut x y a b) = cut (F M x) (F M y) (a * D M x) (b * D M y) := by
  rw [cut,Projection.image_mix hx hy (cut_sum ha hb)]
  change cut _ _ _ _ = _
  rw [div_eq_inv_mul,div_eq_inv_mul b, mul_assoc, mul_assoc (a+b)⁻¹ b,
    cut_scale _ _ _ _ (inv_pos.mpr (add_pos ha hb))]

theorem cut_map {M : Hom} (hx : 0 < D M x) (hy : 0 < D M y)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (l : a * D M x = c * r) (t : b * D M y = c * s) :
    F M (cut x y a b) = cut (F M x) (F M y) r s := by
  rw [cut_image hx hy ha hb,l,t,cut_scale _ _ _ _ hc]

#print axioms cut_sum
#print axioms cut_between
#print axioms cut_symm
#print axioms cut_scale
#print axioms cut_rat
#print axioms cut_denominator
#print axioms cut_image
#print axioms cut_map
end
end PolyHex.WeightedTriangle
