import PlaneCut
import Rational

/-!
  Vertices cut out by rational affine inequalities in real three-space.

  An extreme point is determined by its tight equations even among points
  outside the cell. A rational-linear retraction then gives a rational
  solution of the same equations. The retraction need not preserve order.
-/

namespace PolyHex.RationalVertex
noncomputable section
open Cubical Prescribed PlaneCut Set
open Rational (Scalar)

variable {I : Type} {L : I → X →ₗ[ℝ] ℝ} {d : I → ℝ} {s : I → Bool} {x y : X}

/-- A solution y of the equations active at x may violate other inequalities.
    A short step from x away from y remains feasible and has the same active
    equations. Its equality to the extreme point forces y = x. -/
theorem unique [Fintype I] (e : x ∈ (cell L d s).extremePoints ℝ)
    (agree : tight L d x ⊆ tight L d y) : y = x := by
  obtain ⟨t,ht,hs⟩ := extend_at L d e.1 agree
  have h : tight L d x ⊆ tight L d (x + t • (x-y)) := by
    intro i hi
    change L i (x + t • (x-y)) = d i
    have hx : L i x = d i := hi
    have hy : L i y = d i := agree hi
    rw [map_add, map_smul, map_sub, hx, hy, sub_self, smul_zero, add_zero]
  have he := unique_by_tight L d e hs h
  have hz : t • (x-y) = 0 := add_left_cancel (he.trans (add_zero x).symm)
  exact (sub_eq_zero.mp ((smul_eq_zero_iff_right ht.ne').mp hz)).symm

/-- A left inverse of the rational inclusion as a map of ℚ-vector spaces. -/
theorem retraction : ∃ f : ℝ →ₗ[ℚ] ℚ, ∀ q : ℚ, f (q : ℝ) = q := by
  let j := Algebra.linearMap ℚ ℝ
  have hj : Function.Injective j := Rat.cast_injective
  obtain ⟨f,hf⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  exact ⟨f,fun q => LinearMap.congr_fun hf q⟩

def project (f : ℝ →ₗ[ℚ] ℚ) (x : X) : X := fun i => (f (x i) : ℝ)

theorem project_rational (f : ℝ →ₗ[ℚ] ℚ) (x : X) : RationalPoint (project f x) :=
  fun i => ⟨f (x i),rfl⟩

private theorem basis_rational (i : Fin 3) : RationalPoint (Pi.basisFun ℝ (Fin 3) i) := by
  intro j
  rw [Pi.basisFun_apply, Pi.single_apply]
  split
  · exact Scalar.one
  · exact Scalar.zero

private theorem expand (A : X →ₗ[ℝ] ℝ) (x : X) :
    A x = ∑ i, x i * A (Pi.basisFun ℝ (Fin 3) i) := by
  have h : ∑ i, x i • Pi.basisFun ℝ (Fin 3) i = x := by
    funext j
    simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  conv_lhs => rw [← h]
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]

/-- Evaluation of a form with rational coefficients commutes with the
    coordinatewise projection. Only rational linearity of f is used here. -/
theorem commute (f : ℝ →ₗ[ℚ] ℚ) (A : X →ₗ[ℝ] ℝ)
    (hA : ∀ u, RationalPoint u → Scalar (A u)) (x : X) :
    A (project f x) = (f (A x) : ℝ) := by
  rw [expand A (project f x),expand A x,map_sum,Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨q,hq⟩ := hA _ (basis_rational i)
  change (f (x i) : ℝ) * A (Pi.basisFun ℝ (Fin 3) i) = _
  rw [← hq, mul_comm (x i), ← Rat.smul_def q (x i), map_smul, smul_eq_mul, Rat.cast_mul, mul_comm]

/-- All the rational equalities holding at x can be satisfied simultaneously
    at a rational point. This step does not need a finite index set. -/
theorem rational_solution (hL : ∀ i u, RationalPoint u → Scalar (L i u))
    (hd : ∀ i, Scalar (d i)) (x : X) :
    ∃ y : X, RationalPoint y ∧ tight L d x ⊆ tight L d y := by
  obtain ⟨f,hf⟩ := retraction
  refine ⟨project f x,project_rational f x,?_⟩
  intro i hi
  have he : L i x = d i := hi
  change L i (project f x) = d i
  obtain ⟨q,hq⟩ := hd i
  rw [commute f _ (hL i), he, ← hq, hf]

/-- Every extreme point of a finite intersection of rational closed
    half-spaces has rational coordinates, for either choice of each sign. -/
theorem extreme {I : Type} [Fintype I] {L : I → X →ₗ[ℝ] ℝ} {d : I → ℝ}
    (hL : ∀ i u, RationalPoint u → Scalar (L i u)) (hd : ∀ i, Scalar (d i))
    {s : I → Bool} {x : X} (e : x ∈ (cell L d s).extremePoints ℝ) : RationalPoint x := by
  obtain ⟨y,hy,agree⟩ := rational_solution hL hd x
  exact unique e agree ▸ hy

#print axioms unique
#print axioms retraction
#print axioms project_rational
#print axioms commute
#print axioms rational_solution
#print axioms extreme

end
end PolyHex.RationalVertex
