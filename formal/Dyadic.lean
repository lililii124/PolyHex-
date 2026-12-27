import Parity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Ring

/-!
  Dyadic transfer of a local mod-two edge function in real three-space.
  Only the distances of the three sides enter the local closure condition.
  All midpoint constructions stay in one convex subset of the domain.
-/

namespace PolyHex.Dyadic

noncomputable section

abbrev X := Fin 3 → ℝ
local infixl:65 " ⊕₂ " => Parity.addBit

def mid (x y : X) : X := (2 : ℝ)⁻¹ • (x + y)

def lift (f : X → X → Bool) : ℕ → X → X → Bool
  | 0, x, y => f x y
  | n+1, x, y => lift f n x (mid x y) ⊕₂ lift f n (mid x y) y

def Symmetric (f : X → X → Bool) : Prop := ∀ x y, f x y = f y x

def ClosedAt (f : X → X → Bool) (K : Set X) (δ : ℝ) : Prop :=
  ∀ ⦃x y z : X⦄, x ∈ K → y ∈ K → z ∈ K →
    dist x y < δ → dist y z < δ → dist z x < δ →
    (f x y ⊕₂ f y z) ⊕₂ f z x = false

theorem mid_comm (x y : X) : mid x y = mid y x := by
  unfold mid
  rw [add_comm]

theorem mid_self (x : X) : mid x x = x := by
  rw [mid, ← two_smul ℝ x, inv_smul_smul₀ (ne_of_gt two_pos)]

theorem mid_mem {C : Set X} (hC : Convex ℝ C) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    mid x y ∈ C := by
  rw [mid, smul_add]
  exact hC hx hy (inv_nonneg.mpr (le_of_lt two_pos)) (inv_nonneg.mpr (le_of_lt two_pos))
    (by ring)

/-- A side of the medial triangle is half as long as the parallel original side. -/
theorem dist_mid (x y z : X) : dist (mid x y) (mid x z) = dist y z / 2 := by
  rw [mid, mid, dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt two_pos)), dist_eq_norm, div_eq_mul_inv,
    mul_comm]

theorem dist_left_mid (x y : X) : dist x (mid x y) = dist x y / 2 := by
  simpa only [mid_self] using dist_mid x x y

theorem dist_mid_right (x y : X) : dist (mid x y) y = dist x y / 2 := by
  rw [dist_comm, mid_comm, dist_left_mid, dist_comm y x]

private theorem bit_comm : ∀ a b : Bool, a ⊕₂ b = b ⊕₂ a := by decide

theorem lift_symmetric {f : X → X → Bool} (hs : Symmetric f) (n : ℕ) :
    Symmetric (lift f n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    intro x y
    rw [lift, lift, mid_comm y x, ih x (mid x y), ih (mid x y) y, bit_comm]

private theorem cancel_mid : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ (b ⊕₂ c) = a ⊕₂ c := by decide

/-- On a patch with a common vertex labeling, every intermediate label cancels. -/
theorem lift_telescope {f : X → X → Bool} {C : Set X} (hC : Convex ℝ C)
    (label : X → Bool)
    (h : ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → f x y = label x ⊕₂ label y)
    (n : ℕ) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    lift f n x y = label x ⊕₂ label y := by
  induction n generalizing x y with
  | zero => exact h hx hy
  | succ n ih =>
    have hm := mid_mem hC hx hy
    rw [lift, ih hx hm, ih hm hy, cancel_mid]

private theorem solve_middle : ∀ a b c : Bool,
    (a ⊕₂ b) ⊕₂ c = false → b = a ⊕₂ c := by decide

private theorem rearrange : ∀ a b c d e f : Bool,
    ((c ⊕₂ b) ⊕₂ (e ⊕₂ d)) ⊕₂ (a ⊕₂ f) =
    ((a ⊕₂ b) ⊕₂ (c ⊕₂ d)) ⊕₂ (e ⊕₂ f) := by decide

/-- The middle three edges occur twice, with opposite orientations. -/
private theorem four_triangles {g : X → X → Bool} (hs : Symmetric g)
    {x y z a b c : X}
    (hx : (g x a ⊕₂ g a c) ⊕₂ g c x = false)
    (hy : (g y b ⊕₂ g b a) ⊕₂ g a y = false)
    (hz : (g z c ⊕₂ g c b) ⊕₂ g b z = false)
    (hm : (g a b ⊕₂ g b c) ⊕₂ g c a = false) :
    ((g x a ⊕₂ g a y) ⊕₂ (g y b ⊕₂ g b z)) ⊕₂ (g z c ⊕₂ g c x) = false := by
  rw [hs a b, hs b c, hs c a, solve_middle _ _ _ hy, solve_middle _ _ _ hz,
    solve_middle _ _ _ hx, rearrange] at hm
  exact hm

private theorem half_lt {d δ : ℝ} {n : ℕ} (h : d < 2 ^ (n+1) * δ) :
    d / 2 < 2 ^ n * δ := by
  apply (div_lt_iff₀ two_pos).mpr
  rwa [pow_succ, mul_right_comm] at h

/-- Local labels are enough if the last-level subsegments lie below the threshold. -/
theorem lift_telescope_local {f : X → X → Bool} {C : Set X} {δ : ℝ}
    (hC : Convex ℝ C) (label : X → Bool)
    (h : ∀ ⦃x y : X⦄, x ∈ C → y ∈ C → dist x y < δ → f x y = label x ⊕₂ label y)
    (n : ℕ) {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hxy : dist x y < 2 ^ n * δ) :
    lift f n x y = label x ⊕₂ label y := by
  induction n generalizing x y with
  | zero => exact h hx hy (by simpa only [pow_zero, one_mul] using hxy)
  | succ n ih =>
    have hm := mid_mem hC hx hy
    rw [lift, ih hx hm (by rw [dist_left_mid]; exact half_lt hxy),
      ih hm hy (by rw [dist_mid_right]; exact half_lt hxy), cancel_mid]

/-- The step uses all three corner triangles and the medial triangle. It applies
    equally to degenerate triples, since no affine independence is needed. -/
theorem lift_closed {f : X → X → Bool} {K : Set X} {δ : ℝ} (_hδ : 0 < δ)
    (hs : Symmetric f) (hc : ClosedAt f K δ) (n : ℕ)
    {S : Set X} (hS : Convex ℝ S) (hSK : S ⊆ K) :
    ClosedAt (lift f n) S (2 ^ n * δ) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    intro x y z hx hy hz
    exact hc (hSK hx) (hSK hy) (hSK hz)
  | succ n ih =>
    intro x y z hx hy hz hxy hyz hzx
    have ha := mid_mem hS hx hy
    have hb := mid_mem hS hy hz
    have hc' := mid_mem hS hz hx
    have hab : dist (mid x y) (mid y z) < 2 ^ n * δ := by
      rw [mid_comm x y, dist_mid, dist_comm x z]
      exact half_lt hzx
    have hbc : dist (mid y z) (mid z x) < 2 ^ n * δ := by
      rw [mid_comm y z, dist_mid, dist_comm y x]
      exact half_lt hxy
    have hca : dist (mid z x) (mid x y) < 2 ^ n * δ := by
      rw [mid_comm z x, dist_mid, dist_comm z y]
      exact half_lt hyz
    apply four_triangles (lift_symmetric hs n) (x := x) (y := y) (z := z)
      (a := mid x y) (b := mid y z) (c := mid z x)
    · exact ih hx ha hc' (by rw [dist_left_mid]; exact half_lt hxy)
        (by rw [dist_comm]; exact hca) (by rw [dist_mid_right]; exact half_lt hzx)
    · exact ih hy hb ha (by rw [dist_left_mid]; exact half_lt hyz)
        (by rw [dist_comm]; exact hab) (by rw [dist_mid_right]; exact half_lt hxy)
    · exact ih hz hc' hb (by rw [dist_left_mid]; exact half_lt hzx)
        (by rw [dist_comm]; exact hbc) (by rw [dist_mid_right]; exact half_lt hyz)
    · exact ih ha hb hc' hab hbc hca

theorem lift_diagonal {f : X → X → Bool} {K : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hc : ClosedAt f K δ) (n : ℕ) {x : X} (hx : x ∈ K) :
    lift f n x x = false := by
  induction n with
  | zero =>
    have hxx : dist x x < δ := by rw [dist_self]; exact hδ
    exact (by decide : ∀ a : Bool, (a ⊕₂ a) ⊕₂ a = false → a = false)
      _ (hc hx hx hx hxx hxx hxx)
  | succ n ih => rw [lift, mid_self, ih]; rfl

/-- Once a subdivision is fine enough, further bisections leave its edge value fixed. -/
theorem lift_stable_after {f : X → X → Bool} {K : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hs : Symmetric f) (hc : ClosedAt f K δ) (n k : ℕ)
    {S : Set X} (hS : Convex ℝ S) (hSK : S ⊆ K) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : dist x y < 2 ^ n * δ) :
    lift f (n + k) x y = lift f n x y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : dist x y < 2 ^ (n + k) * δ :=
      lt_of_lt_of_le hxy (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.le_add_right n k)) hδ.le)
    have hh := lt_of_le_of_lt (half_le_self (@dist_nonneg X _ x y)) h
    have htri := lift_closed hδ hs hc (n + k) hS hSK hx (mid_mem hS hx hy) hy
      (by rw [dist_left_mid]; exact hh) (by rw [dist_mid_right]; exact hh)
      (by rw [dist_comm]; exact h)
    rw [lift_symmetric hs (n + k) y x] at htri
    rw [Nat.add_succ, lift, ← ih]
    exact (by decide : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ c = false → a ⊕₂ b = c)
      _ _ _ htri

theorem lift_stable {f : X → X → Bool} {K : Set X} {δ : ℝ} (hδ : 0 < δ)
    (hs : Symmetric f) (hc : ClosedAt f K δ) (n : ℕ)
    {S : Set X} (hS : Convex ℝ S) (hSK : S ⊆ K) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : dist x y < δ) :
    lift f n x y = f x y := by
  simpa only [Nat.zero_add, lift] using lift_stable_after hδ hs hc 0 n hS hSK hx hy
    (by simpa only [pow_zero, one_mul] using hxy)

#print axioms mid_mem
#print axioms dist_mid
#print axioms lift_symmetric
#print axioms lift_telescope
#print axioms lift_telescope_local
#print axioms lift_closed
#print axioms lift_diagonal
#print axioms lift_stable_after
#print axioms lift_stable

end
end PolyHex.Dyadic
