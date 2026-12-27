import HalfTemplateTrace
import Rational

/-!
# Barycentric coordinates of the weighted half template

The three positions are the singleton, the chosen endpoint and the
point on the zero edge. Ratios are normalized after applying weights.
-/
namespace PolyHex.WeightedHalf
open Set Cubical Prescribed Rational
open HalfTemplate (abscissa ordinate node base)
open RealWeights (weightedPoint referenceWeights)
open Projection (F D Hom)
noncomputable section

def coeff (r : Fin 8) : Fin 3 → ℝ :=
  let x := (abscissa r : ℝ)
  let y := (ordinate r : ℝ)
  ![(10 - x - y) / 10, x / 10, y / 10]

def point (v : Fin 3 → X) (w : Fin 3 → ℝ) (r : Fin 8) : X :=
  weightedPoint v (coeff r) w [0,1,2]

def mid (v : Fin 3 → X) (w : Fin 3 → ℝ) : X := point v w 3

theorem coeff_nonneg (r : Fin 8) (i : Fin 3) : 0 ≤ coeff r i := by
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · have h : (abscissa r : ℝ) + (ordinate r : ℝ) ≤ 10 := by
      exact_mod_cast (by decide : ∀ r, abscissa r + ordinate r ≤ 10) r
    exact div_nonneg (by linarith only [h] : 0 ≤ 10 - (abscissa r : ℝ) - (ordinate r : ℝ))
      (by norm_num)
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · exact div_nonneg (Nat.cast_nonneg _) (by norm_num)

theorem coeff_sum (r : Fin 8) : coeff r 0 + coeff r 1 + coeff r 2 = 1 := by
  simp [coeff]
  ring

theorem coeff_active (r : Fin 8) : ∃ i ∈ ([0,1,2] : List (Fin 3)), 0 < coeff r i := by
  by_contra h
  have a : ∀ i ∈ ([0,1,2] : List (Fin 3)), coeff r i ≤ 0 :=
    fun i hi => le_of_not_gt (fun hp => h ⟨i,hi,hp⟩)
  linarith only [coeff_sum r,a 0 (by simp),a 1 (by simp),a 2 (by simp)]

theorem coeff_rational (r : Fin 8) : Coords (coeff r) := by
  have x : Scalar (abscissa r) := ⟨abscissa r, Rat.cast_natCast _⟩
  have y : Scalar (ordinate r) := ⟨ordinate r, Rat.cast_natCast _⟩
  have t : Scalar 10 := ⟨10, by norm_num⟩
  intro i
  fin_cases i
  · exact ((t.sub x).sub y).div t
  · exact x.div t
  · exact y.div t

theorem point_rational {v : Fin 3 → X} {w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) (rv : ∀ i, RationalPoint (v i))
    (rw : ∀ i, Scalar (w i)) (r : Fin 8) : RationalPoint (point v w r) :=
  (Rational.weighted rv (coeff_rational r) rw hw (coeff_nonneg r) (coeff_active r)).2

theorem point_reference (r : Fin 8) : point base (fun _ => 1) r = node r := by
  have h : coeff r 0 + (coeff r 1 + coeff r 2) = 1 := by rw [← add_assoc,coeff_sum]
  funext j
  simp only [point,weightedPoint,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    add_zero,one_mul,h,div_one]
  fin_cases j <;>
    simp [base,HalfTemplate.s,HalfTemplate.i,HalfTemplate.m,node,HalfTemplate.embed,coeff]
  exact Or.inr rfl

theorem point_map {u v : Fin 3 → X} {a w : Fin 3 → ℝ} {M : Hom} {c : ℝ}
    (hd : ∀ i, 0 < D M (u i)) (maps : ∀ i, F M (u i) = v i)
    (hw : ∀ i, 0 < w i) (hc : 0 < c) (compat : ∀ i, a i * D M (u i) = c * w i)
    (r : Fin 8) : F M (point u a r) = point v w r := by
  have eq : a = referenceWeights M u w c := by
    funext i
    exact (eq_div_iff (hd i).ne').mpr (compat i)
  rw [eq]
  exact (RealWeights.transport_point M u v (coeff r) w c [0,1,2] hd maps hw
    (coeff_nonneg r) (coeff_active r) hc).2

theorem mid_eq (v : Fin 3 → X) (w : Fin 3 → ℝ) :
    mid v w = (w 0 / (w 0 + w 2)) • v 0 + (w 2 / (w 0 + w 2)) • v 2 := by
  funext j
  norm_num [mid,point,weightedPoint,coeff,abscissa,ordinate]
  rw [show w 0 * (1/2:ℝ) + w 2 * (1/2:ℝ) = (w 0 + w 2) / 2 by ring]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  congr 1
  ring

theorem mid_between (v : Fin 3 → X) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    mid v w ∈ openSegment ℝ (v 0) (v 2) := by
  have h := add_pos (hw 0) (hw 2)
  exact ⟨_,_,div_pos (hw 0) h,div_pos (hw 2) h,
    by rw [← add_div,div_self h.ne'],(mid_eq v w).symm⟩

#print axioms coeff_nonneg
#print axioms coeff_sum
#print axioms coeff_active
#print axioms coeff_rational
#print axioms point_rational
#print axioms point_reference
#print axioms point_map
#print axioms mid_eq
#print axioms mid_between
end
end PolyHex.WeightedHalf
