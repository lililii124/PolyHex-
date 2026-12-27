import Dyadic
import Mathlib.Tactic.Linarith

/-!
  Mod-two evaluation on parameterized singular edges. The subdivision is
  performed in the source interval, so the image of its midpoint can be
  different from the midpoint of the image endpoints. Only parameter values
  in the closed unit interval enter the evaluation.
-/

namespace PolyHex.Singular

noncomputable section

abbrev X := Dyadic.X
abbrev Path := ℝ → X
local infixl:65 " ⊕₂ " => Parity.addBit

def line (a b : X) (t : ℝ) : X := (1 - t) • a + t • b
def side (σ : X → X) (a b : X) : Path := fun t => σ (line a b t)
def rev (γ : Path) : Path := fun t => γ (1 - t)

/-- Sum the edge values over the consecutive subintervals of length 2⁻ⁿ. -/
def cost (f : X → X → Bool) : ℕ → Path → Bool
  | 0, γ => f (γ 0) (γ 1)
  | n+1, γ => cost f n (fun t => γ (t / 2)) ⊕₂ cost f n (fun t => γ ((1 + t) / 2))

theorem cost_congr (f : X → X → Bool) (n : ℕ) {γ η : Path}
    (h : Set.EqOn γ η (Set.Icc (0 : ℝ) 1)) : cost f n γ = cost f n η := by
  induction n generalizing γ η with
  | zero =>
    rw [cost, cost, h (Set.left_mem_Icc.mpr zero_le_one), h (Set.right_mem_Icc.mpr zero_le_one)]
  | succ n ih =>
    rw [cost, cost]
    apply congrArg₂ Parity.addBit
    · apply ih
      intro t ht
      apply h
      constructor <;> linarith only [ht.1, ht.2]
    · apply ih
      intro t ht
      apply h
      constructor <;> linarith only [ht.1, ht.2]

private theorem bit_comm : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a := by decide

/-- Reversal exchanges the two half-paths and reverses each of them. -/
theorem cost_rev {f : X → X → Bool} (hs : Dyadic.Symmetric f) (n : ℕ) (γ : Path) :
    cost f n (rev γ) = cost f n γ := by
  induction n generalizing γ with
  | zero =>
    simp only [cost, rev, sub_zero, sub_self]
    exact hs _ _
  | succ n ih =>
    have left : (fun t => rev γ (t / 2)) = rev (fun t => γ ((1 + t) / 2)) := by
      funext t
      apply congrArg γ
      ring
    have right : (fun t => rev γ ((1 + t) / 2)) = rev (fun t => γ (t / 2)) := by
      funext t
      apply congrArg γ
      ring
    rw [cost, cost, left, right, ih, ih, bit_comm]

theorem rev_line (a b : X) : rev (line a b) = line b a := by
  funext t
  simp only [rev, line, sub_sub_cancel, add_comm]

theorem rev_side (σ : X → X) (a b : X) : rev (side σ a b) = side σ b a := by
  funext t
  exact congrArg σ (congrFun (rev_line a b) t)

private theorem line_left (a b : X) (t : ℝ) :
    line a b (t / 2) = line a (Dyadic.mid a b) t := by
  funext i
  simp only [line, Dyadic.mid, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem line_right (a b : X) (t : ℝ) :
    line a b ((1 + t) / 2) = line (Dyadic.mid a b) b t := by
  funext i
  simp only [line, Dyadic.mid, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

/-- Pull back the edge function along σ before subdividing the source side. -/
theorem cost_side (f : X → X → Bool) (n : ℕ) (σ : X → X) (a b : X) :
    cost f n (side σ a b) = Dyadic.lift (fun x y => f (σ x) (σ y)) n a b := by
  induction n generalizing a b with
  | zero => simp [cost, side, line, Dyadic.lift]
  | succ n ih =>
    have left : (fun t => side σ a b (t / 2)) = side σ a (Dyadic.mid a b) := by
      funext t
      exact congrArg σ (line_left a b t)
    have right : (fun t => side σ a b ((1 + t) / 2)) = side σ (Dyadic.mid a b) b := by
      funext t
      exact congrArg σ (line_right a b t)
    rw [cost, left, right, ih, ih, Dyadic.lift]

theorem cost_line (f : X → X → Bool) (n : ℕ) (a b : X) :
    cost f n (line a b) = Dyadic.lift f n a b :=
  cost_side f n id a b

theorem cost_const_succ (f : X → X → Bool) (n : ℕ) (a : X) :
    cost f (n + 1) (fun _ => a) = false := by
  rw [cost]
  exact (by decide : ∀ b : Bool, b ⊕₂ b = false) _

theorem cost_const (f : X → X → Bool) (n : ℕ) (a : X) (h : f a a = false) :
    cost f n (fun _ => a) = false := by
  cases n with
  | zero => exact h
  | succ n => exact cost_const_succ f n a

#print axioms cost_congr
#print axioms cost_rev
#print axioms rev_line
#print axioms rev_side
#print axioms cost_side
#print axioms cost_line
#print axioms cost_const_succ
#print axioms cost_const

end
end PolyHex.Singular
