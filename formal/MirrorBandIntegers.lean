import MirrorBandChart
import ReferenceRational

/-!
# Integer certificates for the homogeneous column relation

The final coordinate is checked as well as the three spatial ones.
A single positive integer row encodes the four affine half-heights.
-/
namespace PolyHex.MirrorBand.IntData
open Set Cubical Prescribed HexSupport
open Rational (Scalar)
open RealWeights (lift lift_coord lift_last)
open Turns (Point)
noncomputable section

abbrev Steps := Fin 4 → ℤ
def proj (p : Point) (j : Fin 3) : ℤ := ![p.x,p.y,p.z] j

def Check (x y : Turns.Quad) (u : ℤ) (t : Steps) : Prop :=
  0 < u ∧ (∀ i, 0 < t i) ∧ t 0 + t 2 = t 1 + t 3 ∧
  (∀ j, proj (x.vertex 0) j + proj (x.vertex 2) j =
      proj (x.vertex 1) j + proj (x.vertex 3) j) ∧
  (∀ i, t 0 * (u - 1) = t i * (u - 1)) ∧
  ∀ i j, t 0 * (u * proj (y.vertex i) j - proj (x.vertex i) j) =
    t i * (u * proj (y.vertex 0) j - proj (x.vertex 0) j)

instance (x y : Turns.Quad) (u : ℤ) (t : Steps) : Decidable (Check x y u t) := by
  unfold Check
  infer_instance

def heights (t : Steps) (pos : ∀ i, 0 < t i) (s : t 0 + t 2 = t 1 + t 3) : Model where
  a := ((t 1 : ℝ) - t 0)/2
  b := ((t 3 : ℝ) - t 0)/2
  c := ((t 1 : ℝ) + t 3)/2
  positive := by
    have eq : (t 0 : ℝ) + t 2 = t 1 + (t 3 : ℝ) := by exact_mod_cast s
    have h (i) : 0 < (t i : ℝ) := Int.cast_pos.mpr (pos i)
    intro i j
    cases i <;> cases j <;> simp [sign] <;> linarith only [eq,h 0,h 1,h 2,h 3]

theorem heights_eq (t : Steps) (pos s) (i) :
    (heights t pos s).height (base i) = (t i : ℝ) := by
  have eq : (t 0 : ℝ) + t 2 = t 1 + (t 3 : ℝ) := by exact_mod_cast s
  fin_cases i
  · change ((t 1 : ℝ) + t 3)/2 + (t 1 - (t 0 : ℝ))/2 * (-1) +
      (t 3 - (t 0 : ℝ))/2 * (-1) = (t 0 : ℝ)
    ring
  · change ((t 1 : ℝ) + t 3)/2 + (t 1 - (t 0 : ℝ))/2 * 1 +
      (t 3 - (t 0 : ℝ))/2 * (-1) = (t 1 : ℝ)
    ring
  · change ((t 1 : ℝ) + t 3)/2 + (t 1 - (t 0 : ℝ))/2 * 1 +
      (t 3 - (t 0 : ℝ))/2 * 1 = (t 2 : ℝ)
    linarith only [eq]
  · change ((t 1 : ℝ) + t 3)/2 + (t 1 - (t 0 : ℝ))/2 * (-1) +
      (t 3 - (t 0 : ℝ))/2 * 1 = (t 3 : ℝ)
    ring

theorem integer_rat (a : ℤ) : Scalar (a : ℝ) := ⟨a,by norm_num⟩

theorem heights_rat (t : Steps) (pos s) : (heights t pos s).Rational := by
  have two : Scalar 2 := ⟨2,by norm_num⟩
  exact ⟨((integer_rat _).add (integer_rat _)).div two,
    ((integer_rat _).sub (integer_rat _)).div two,
    ((integer_rat _).sub (integer_rat _)).div two⟩

theorem real_proj (x : Turns.Quad) (den : ℤ) (i j) :
    x.real den i j = (proj (x.vertex i) j : ℝ) / den := by
  fin_cases j <;> rfl

variable {x y : Turns.Quad} {u : ℤ} {t : Steps} (h : Check x y u t) (den : ℤ)

include h in
theorem first_real : x.real den 0 + x.real den 2 = x.real den 1 + x.real den 3 := by
  funext j
  simp only [Pi.add_apply,real_proj,← add_div,← Int.cast_add,h.2.2.2.1 j]

include h in
theorem ratio_real (i) :
    (t 0 : ℝ) • ((u : ℝ) • lift (y.real den i) - lift (x.real den i)) =
    (t i : ℝ) • ((u : ℝ) • lift (y.real den 0) - lift (x.real den 0)) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change (t 0 : ℝ) * ((u : ℝ) * lift _ 3 - lift _ 3) =
      (t i : ℝ) * ((u : ℝ) * lift _ 3 - lift _ 3)
    simp only [lift_last,mul_one]
    exact_mod_cast (h.2.2.2.2.1 i)
  · simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,lift_coord,real_proj,
      ← mul_div_assoc,← sub_div]
    exact congrArg (fun z : ℝ => z / den)
      (by exact_mod_cast (h.2.2.2.2.2 i j) : (t 0 : ℝ) * (u * (proj (y.vertex i) j : ℝ) -
        proj (x.vertex i) j) = (t i : ℝ) * (u * (proj (y.vertex 0) j : ℝ) - proj (x.vertex 0) j))

def data (p : Planes (stack (x.real den) (y.real den))) :
    ColumnData (x.real den) (y.real den) (u : ℝ) where
  planes := p
  model := heights t h.2.1 h.2.2.1
  pos := Int.cast_pos.mpr h.1
  first := first_real h den
  ratio i := by
    rw [heights_eq,heights_eq]
    exact ratio_real h den i
  rational := heights_rat _ _ _
  factor_rat := integer_rat _
  x_rat i := (x.vertex i).rational den
  y_rat i := (y.vertex i).rational den

#print axioms Check
#print axioms heights
#print axioms heights_eq
#print axioms integer_rat
#print axioms heights_rat
#print axioms real_proj
#print axioms first_real
#print axioms ratio_real
#print axioms data
end
end PolyHex.MirrorBand.IntData
