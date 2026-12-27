import ReflectionSpace
import HexCertificate
import Rational

/-!
# A symmetric band with positive affine half-height

The base square is indexed counterclockwise from its lower left corner.
The top, mirror and bottom layers are denoted by hi, mid and lo.
Only the four vertex inequalities are needed for positive height.
-/
namespace PolyHex.MirrorBand
open Reflection Set Cubical Prescribed
open PolyHex.Rational (Scalar)
noncomputable section

def sign (i : Bool) : ℝ := if i then 1 else -1
def xy (i j : Bool) : Plane := ![sign i,sign j]
def base (i : Fin 4) : Plane := ![xy false false,xy true false,xy true true,xy false true] i
def square : Set Plane := {x | |x 0| ≤ 1 ∧ |x 1| ≤ 1}
def mid (i : Fin 4) : X := flat (base i,0)

structure Model where
  c : ℝ
  a : ℝ
  b : ℝ
  positive : ∀ i j, 0 < c + a * sign i + b * sign j

theorem xy_mem (i j : Bool) : xy i j ∈ square := by
  change |sign i| ≤ 1 ∧ |sign j| ≤ 1
  cases i <;> cases j <;> simp [sign]

theorem base_mem (i : Fin 4) : base i ∈ square := by
  fin_cases i
  · exact xy_mem false false
  · exact xy_mem true false
  · exact xy_mem true true
  · exact xy_mem false true

theorem base_cycle (i : Fin 4) : base i =
    xy (CubeExample.cycle 4 i).1 (CubeExample.cycle 4 i).2.1 := by fin_cases i <;> rfl

private theorem sign_rat (i : Bool) : Scalar (sign i) := by
  cases i
  · exact ⟨-1,by norm_num [sign]⟩
  · exact Scalar.one

theorem base_rat (i : Fin 4) : PolyHex.Rational.Coords (base i) := by
  rw [base_cycle]
  intro j
  fin_cases j <;> exact sign_rat _

theorem mid_rat (i : Fin 4) : RationalPoint (mid i) := by
  intro j
  fin_cases j
  · exact base_rat i 0
  · exact base_rat i 1
  · exact Scalar.zero

namespace Model
variable (D : Model)

def height (x : Plane) : ℝ := D.c + D.a * x 0 + D.b * x 1
def hi (i : Fin 4) : X := flat (base i,D.height (base i))
def lo (i : Fin 4) : X := flat (base i,-D.height (base i))

def Rational : Prop := Scalar D.c ∧ Scalar D.a ∧ Scalar D.b

private theorem neg_abs (x : ℝ) : ∃ i, x * sign i = -|x| := by
  rcases le_total 0 x with h|h
  · exact ⟨false,by simp [sign,abs_of_nonneg h]⟩
  · exact ⟨true,by simp [sign,abs_of_nonpos h]⟩

theorem margin : |D.a| + |D.b| < D.c := by
  obtain ⟨i,hi⟩ := neg_abs D.a
  obtain ⟨j,hj⟩ := neg_abs D.b
  have h := D.positive i j
  rw [hi,hj] at h
  linarith

theorem center_pos : 0 < D.c :=
  (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans_lt D.margin

private theorem term_bound (a : ℝ) {x : ℝ} (h : |x| ≤ 1) :
    -|a| ≤ a*x ∧ a*x ≤ |a| := by
  rw [← abs_le,abs_mul]
  exact (mul_le_mul_of_nonneg_left h (abs_nonneg a)).trans_eq (mul_one _)

theorem height_pos {x : Plane} (h : x ∈ square) : 0 < D.height x := by
  unfold height
  linarith only [D.margin,(term_bound D.a h.1).1,(term_bound D.b h.2).1]

theorem height_bound {x : Plane} (h : x ∈ square) : D.height x ≤ 2 * D.c := by
  unfold height
  linarith only [D.margin,(term_bound D.a h.1).2,(term_bound D.b h.2).2]

def supports : Supports (Fin 5) where
  η := D.c/2
  n := ![-LinearMap.proj 0,LinearMap.proj 0,-LinearMap.proj 1,LinearMap.proj 1,
    -(D.a • LinearMap.proj 0 + D.b • LinearMap.proj 1)]
  a := ![0,0,0,0,1]
  c := ![1,1,1,1,D.c]
  pos := half_pos D.center_pos
  up := by intro i; fin_cases i <;> norm_num
  inside := by
    intro i
    fin_cases i <;> norm_num
    linarith only [D.center_pos]

theorem inequalities (x : Plane) (z : ℝ) :
    (∀ i, D.supports.n i x + D.supports.a i * z ≤ D.supports.c i) ↔
      x ∈ square ∧ z ≤ D.height x := by
  change _ ↔ (|x 0| ≤ 1 ∧ |x 1| ≤ 1) ∧ z ≤ D.c + D.a * x 0 + D.b * x 1
  simp only [Fin.forall_fin_succ,IsEmpty.forall_iff,and_true,supports,Matrix.cons_val_zero,
    Matrix.cons_val_succ,LinearMap.neg_apply,LinearMap.proj_apply,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,zero_mul,add_zero,one_mul,abs_le]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨⟨⟨by linarith only [a],b⟩,⟨by linarith only [c],d⟩⟩,by linarith only [e]⟩
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,e⟩
    exact ⟨by linarith only [a],b,by linarith only [c],d,by linarith only [e]⟩

theorem mem_upper (v : Point) : v ∈ upper D.supports ↔
    0 ≤ v.2 ∧ v.1 ∈ square ∧ v.2 ≤ D.height v.1 :=
  and_congr_right (fun _ => D.inequalities _ _)

theorem mem_solid (v : Point) : v ∈ solid D.supports ↔
    v.1 ∈ square ∧ |v.2| ≤ D.height v.1 :=
  D.inequalities _ _

theorem bounds : HeightBound D.supports := by
  refine ⟨2 * D.c,mul_pos two_pos D.center_pos,fun v hv => ?_⟩
  obtain ⟨_,h,l⟩ := (D.mem_upper v).mp hv
  exact l.trans (D.height_bound h)

variable {D}
theorem Rational.eta (h : D.Rational) : Scalar D.supports.η :=
  h.1.div (show Scalar 2 from ⟨2,by norm_num⟩)

theorem Rational.height (h : D.Rational) (i : Fin 4) : Scalar (D.height (base i)) :=
  (h.1.add (h.2.1.mul (base_rat i 0))).add (h.2.2.mul (base_rat i 1))

theorem Rational.hi (h : D.Rational) (i : Fin 4) : RationalPoint (D.hi i) := by
  intro j
  fin_cases j
  · exact base_rat i 0
  · exact base_rat i 1
  · exact h.height i

theorem Rational.lo (h : D.Rational) (i : Fin 4) : RationalPoint (D.lo i) := by
  intro j
  fin_cases j
  · exact base_rat i 0
  · exact base_rat i 1
  · change Scalar (-D.height (base i))
    rw [← zero_sub]
    exact Scalar.zero.sub (h.height i)

#print axioms height
#print axioms hi
#print axioms lo
#print axioms Rational
#print axioms margin
#print axioms center_pos
#print axioms height_pos
#print axioms height_bound
#print axioms supports
#print axioms inequalities
#print axioms mem_upper
#print axioms mem_solid
#print axioms bounds
#print axioms Rational.eta
#print axioms Rational.height
#print axioms Rational.hi
#print axioms Rational.lo
end Model
#print axioms sign
#print axioms xy
#print axioms base
#print axioms square
#print axioms mid
#print axioms Model
#print axioms xy_mem
#print axioms base_mem
#print axioms base_cycle
#print axioms base_rat
#print axioms mid_rat
end
end PolyHex.MirrorBand
