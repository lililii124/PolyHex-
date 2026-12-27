import SingularData
import Stars
import Necessity
import Mathlib.Tactic.FinCases

/-!
Geometric necessity for arbitrary finite singular chains.
The subdivision level may depend on the chain. No input triangulation,
common refinement, or homology comparison with the output is assumed.
-/

namespace PolyHex.Singular
open PolyHex.Parity PolyHex.Cubical Set
local infixl:65 " ⊕₂ " => addBit

theorem Δ_compact : IsCompact Δ := by
  have h : IsClosed Δ := by
    have h₁ : IsClosed {p : X | ∀ i, 0 ≤ p i} :=
      isClosed_le (continuous_const (y := (0 : X))) continuous_id
    have h₂ : IsClosed {p : X | p 0 + p 1 + p 2 = 1} :=
      isClosed_eq (((continuous_apply 0).add (continuous_apply 1)).add
        (continuous_apply 2)) continuous_const
    exact h₁.inter h₂
  refine (isCompact_Icc (a := (0 : X)) (b := (1 : X))).of_isClosed_subset h ?_
  rintro p ⟨hp,hs⟩
  refine ⟨hp,fun i => ?_⟩
  change p i ≤ (1 : ℝ)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, Fin.reduceFinMk] <;>
    linarith [hp 0,hp 1,hp 2]

theorem Δ_convex : Convex ℝ Δ := by
  rintro x ⟨hx,sx⟩ y ⟨hy,sy⟩ a b ha hb h
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · change a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2) = 1
    rw [← show a * (x 0 + x 1 + x 2) + b * (y 0 + y 1 + y 2) =
      a * x 0 + b * y 0 + (a * x 1 + b * y 1) + (a * x 2 + b * y 2) by ring]
    rw [sx, sy, mul_one, mul_one, h]

theorem A_mem : A ∈ Δ := by
  constructor
  · intro i; fin_cases i <;> simp [A]
  · simp [A]

theorem B_mem : B ∈ Δ := by
  constructor
  · intro i; fin_cases i <;> simp [B]
  · simp [B]

theorem C_mem : C ∈ Δ := by
  constructor
  · intro i; fin_cases i <;> simp [C]
  · simp [C]

variable {K : Set X} {q : ℕ} {f : X → X → Bool} {δ : ℝ}

/-- Uniform continuity is used in the parameter triangle, even for
    singular maps whose image need not be a flat triangle. -/
theorem pullback_small (s : Simplex K) (hδ : 0 < δ) (hc : Dyadic.ClosedAt f K δ) :
    ∃ ε : ℝ, 0 < ε ∧ Dyadic.ClosedAt (fun x y => f (s.map x) (s.map y)) Δ ε := by
  obtain ⟨ε,hε,h⟩ := Metric.uniformContinuousOn_iff.mp
    (Δ_compact.uniformContinuousOn_of_continuous s.cont) δ hδ
  exact ⟨ε,hε,fun _ _ _ hx hy hz dxy dyz dzx =>
    hc (s.into hx) (s.into hy) (s.into hz)
      (h _ hx _ hy dxy) (h _ hy _ hz dyz) (h _ hz _ hx dzx)⟩

theorem simplex_eventually (s : Simplex K) (hδ : 0 < δ) (hs : Dyadic.Symmetric f)
    (hc : Dyadic.ClosedAt f K δ) :
    ∃ N : ℕ, ∀ n ≥ N, rim (cost f n) s = false := by
  obtain ⟨ε,hε,h⟩ := pullback_small s hδ hc
  obtain ⟨r,hr⟩ := Metric.isBounded_iff.mp Δ_compact.isBounded
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (r/ε) (one_lt_two : (1:ℝ) < 2)
  refine ⟨N,?_⟩
  intro n hn
  have big := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (pow_le_pow_right₀ one_le_two hn))
  unfold rim
  rw [cost_side,cost_side,cost_side]
  exact Dyadic.lift_closed hε (fun _ _ => hs _ _) h n Δ_convex (Subset.refl Δ)
    A_mem B_mem C_mem (lt_of_le_of_lt (hr A_mem B_mem) big)
      (lt_of_le_of_lt (hr B_mem C_mem) big) (lt_of_le_of_lt (hr C_mem A_mem) big)

theorem chain_eventually (chain : List (Simplex K)) (hδ : 0 < δ)
    (hs : Dyadic.Symmetric f) (hc : Dyadic.ClosedAt f K δ) :
    ∃ N : ℕ, ∀ n ≥ N, total chain (rim (cost f n)) = false := by
  induction chain with
  | nil => exact ⟨0,fun _ _ => rfl⟩
  | cons s rest ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := simplex_eventually s hδ hs hc
    refine ⟨max M N,?_⟩
    intro n hn
    rw [total,hN n ((le_max_right M N).trans hn),hM n ((le_max_left M N).trans hn)]
    rfl

/-- Condition (ii). Chosen vertices are local. A global two-coloring
    of the mesh is neither an input nor a conclusion of this result. -/
theorem even_of_mesh {ι : Type} [Finite ι] (m : Cubical.Mesh K ι)
    (compact : IsCompact K) (edges : Fin q → X × X)
    (occurs : ∀ j, m.Edge (edges j).1 (edges j).2) : EvenBoundaries K edges := by
  intro v h
  obtain ⟨chain,bounds⟩ := h
  obtain ⟨δ,hδ,pick,cover⟩ := m.uniform_stars compact
  let f := fun x y => m.diff (pick x) (pick y)
  have hs : Dyadic.Symmetric f := fun _ _ => m.diff_symm _ _
  obtain ⟨n,hn⟩ := chain_eventually chain hδ hs (m.short_closed hδ cover)
  have hw : Test (cost f n) := ⟨fun h => cost_congr f n h,cost_rev hs n⟩
  have val (j : Fin q) : cost f n (line (edges j).1 (edges j).2) = true := by
    obtain ⟨i,u,v,adj,hu,hv⟩ := occurs j
    rw [← hu,← hv,cost_line]
    exact (m.lift_on_corners hδ cover n i u v).trans (bit_edge u v adj)
  have eq := bounds (cost f n) hw
  rw [hn n le_rfl,funext val,Necessity.dot_ones] at eq
  exact eq.symm

/-- Both necessary conditions without a boundary transfer hypothesis. -/
theorem necessary {H I F : ℕ} (m : Cubical.Mesh K (Fin H))
    (compact : IsCompact K) (inc : Necessity.FacetIncidences H I F)
    (edges : Fin q → X × X) (occurs : ∀ j, m.Edge (edges j).1 (edges j).2) :
    F % 2 = 0 ∧ EvenBoundaries K edges :=
  ⟨Necessity.even_faces inc,even_of_mesh m compact edges occurs⟩

#print axioms Δ_compact
#print axioms Δ_convex
#print axioms pullback_small
#print axioms simplex_eventually
#print axioms chain_eventually
#print axioms even_of_mesh
#print axioms necessary

end PolyHex.Singular
