import HexSupport
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# A basis from the three planes at any corner

The three edges leaving a corner have a diagonal evaluation matrix
against its incident cuts. Strict inequalities give positive diagonal
entries. This proves both full dimension and a local coordinate formula.
-/
namespace PolyHex.HexSupport
open Cubical Set Prescribed CubeExample

def wall (u : Corner) (i : Fin 3) : Fin 6 :=
  ![if u.1 then 1 else 0,if u.2.1 then 3 else 2,if u.2.2 then 5 else 4] i

def flip (u : Corner) (i : Fin 3) : Corner :=
  ![(!u.1,u.2.1,u.2.2),(u.1,!u.2.1,u.2.2),(u.1,u.2.1,!u.2.2)] i

theorem wall_on : ∀ u i, On (wall u i) u := by decide
theorem wall_flip : ∀ u i j, On (wall u i) (flip u j) ↔ i ≠ j := by decide
theorem wall_unique : ∀ u v, (∀ i, On (wall u i) v) → u = v := by decide

namespace Planes
variable {p : Corner → X} (P : Planes p)

theorem lower (f : Fin 6) (u : Corner) : P.rhs f ≤ P.cut f (p u) := by
  by_cases h : On f u
  · exact (P.eq f u h).ge
  · exact (P.pos f u h).le

theorem on_iff (f : Fin 6) (u : Corner) : P.cut f (p u) = P.rhs f ↔ On f u :=
  ⟨fun eq => by_contra (fun bad => (P.pos f u bad).ne' eq),P.eq f u⟩

include P in
theorem inj : Function.Injective p := by
  intro u v he
  exact wall_unique u v (fun i => (P.on_iff _ _).mp
    ((congrArg (P.cut (wall u i)) he.symm).trans (P.eq _ _ (wall_on u i))))

def axisVec (p : Corner → X) (u : Corner) (i : Fin 3) := p (flip u i) - p u

noncomputable def localMap (u : Corner) : X →ₗ[ℝ] X :=
  LinearMap.pi (fun i => P.cut (wall u i))

theorem at_self (u : Corner) (i : Fin 3) :
    P.localMap u (p u) i = P.rhs (wall u i) := P.eq _ _ (wall_on u i)

theorem off_diag (u : Corner) (i j : Fin 3) (ne : i ≠ j) :
    P.localMap u (axisVec p u j) i = 0 := by
  rw [axisVec,map_sub,Pi.sub_apply,P.at_self]
  exact sub_eq_zero.mpr (P.eq _ _ ((wall_flip _ _ _).mpr ne))

theorem diag_pos (u : Corner) (i : Fin 3) :
    0 < P.localMap u (axisVec p u i) i := by
  rw [axisVec,map_sub,Pi.sub_apply,P.at_self]
  exact sub_pos.mpr (P.pos _ _ (fun h => (wall_flip _ _ _).mp h rfl))

noncomputable def expansion (u : Corner) (x : X) : X :=
  ∑ i, (x i / P.localMap u (axisVec p u i) i) • axisVec p u i

theorem right_inv (u : Corner) (x : X) :
    P.localMap u (P.expansion u x) = x := by
  funext i
  rw [expansion,map_sum,Finset.sum_apply,Finset.sum_eq_single i]
  · simp only [map_smul,Pi.smul_apply,smul_eq_mul]
    exact div_mul_cancel₀ _ (P.diag_pos u i).ne'
  · intro j _ ne
    rw [map_smul,Pi.smul_apply,P.off_diag u i j ne.symm,smul_zero]
  · intro h
    exact (h (Finset.mem_univ _)).elim

theorem local_injective (u : Corner) : Function.Injective (P.localMap u) :=
  LinearMap.injective_iff_surjective.mpr (fun x => ⟨_,P.right_inv u x⟩)

noncomputable def ratio (u : Corner) (x : X) (i : Fin 3) : ℝ :=
  P.localMap u (x - p u) i / P.localMap u (axisVec p u i) i

theorem decompose (u : Corner) (x : X) :
    (∑ i, P.ratio u x i • axisVec p u i) = x - p u :=
  P.local_injective u (P.right_inv u (P.localMap u (x - p u)))

theorem ratio_nonneg (u v : Corner) (i : Fin 3) : 0 ≤ P.ratio u (p v) i := by
  apply div_nonneg _ (P.diag_pos u i).le
  rw [map_sub,Pi.sub_apply,P.at_self]
  exact sub_nonneg.mpr (P.lower _ _)

theorem ratio_pos {u v : Corner} {i : Fin 3} (h : ¬ On (wall u i) v) :
    0 < P.ratio u (p v) i := by
  apply div_pos _ (P.diag_pos u i)
  rw [map_sub,Pi.sub_apply,P.at_self]
  exact sub_pos.mpr (P.pos _ _ h)

theorem ratio_zero {u v : Corner} {i : Fin 3} (h : On (wall u i) v) :
    P.ratio u (p v) i = 0 := by
  rw [ratio,map_sub,Pi.sub_apply,P.at_self,
    show P.localMap u (p v) i = _ from P.eq _ _ h,sub_self,zero_div]

include P in
theorem full : (interior (body p)).Nonempty := by
  apply interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
  apply top_unique
  intro x _
  let u : Corner := (false,false,false)
  have mem (v : Corner) : p v ∈ affineSpan ℝ (range p) :=
    subset_affineSpan ℝ _ (mem_range_self _)
  have step : x - p u ∈ (affineSpan ℝ (range p)).direction := by
    rw [← P.decompose u x]
    refine Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ ?_)
    exact AffineSubspace.vsub_mem_direction (mem (flip u i)) (mem u)
  have h := AffineSubspace.vadd_mem_of_mem_direction step (mem u)
  simpa only [vadd_eq_add,sub_add_cancel] using h

#print axioms lower
#print axioms on_iff
#print axioms inj
#print axioms off_diag
#print axioms diag_pos
#print axioms right_inv
#print axioms local_injective
#print axioms decompose
#print axioms ratio_nonneg
#print axioms ratio_pos
#print axioms ratio_zero
#print axioms full
end Planes

#print axioms wall_on
#print axioms wall_flip
#print axioms wall_unique

end PolyHex.HexSupport
