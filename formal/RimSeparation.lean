import FanHeight
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Heights exposing each individual rim vertex

No two rim vertices determine the same positive ray from the apex.
For each ordered pair, separate those rays by a linear functional
centered at the apex. Sum the positive parts of these functionals.
Their linear pieces at any one vertex give a strict support there.
-/

namespace PolyHex.Prescribed.PlanarFan
open Set Cubical
open Cone (ray)
noncomputable section

variable {I : Type} (P : PlanarFan I) {x y : X}

theorem tip_ne (hx : x ∈ P.tips) : x ≠ P.v := by
  intro eq
  exact P.missing (eq ▸ P.tips_sub hx)

theorem tip_ray (hx : x ∈ P.tips) (hy : y ∈ P.tips) {a : ℝ} (ha : 0 < a)
    (eq : a • (x - P.v) = y - P.v) : x = y := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨j,hj⟩ := hy
  have hit : ray P.v (x-P.v) 1 ∈ P.B i := by
    simpa only [ray,one_smul,add_sub_cancel] using hi.1
  have step : ray P.v (x-P.v) a = y := by rw [ray,eq,add_sub_cancel]
  have same := P.ray_unique zero_lt_one ⟨i,hit⟩ ha ⟨j,step.symm ▸ hj.1⟩
  simpa only [← same,ray,one_smul,add_sub_cancel] using step

theorem separate_tips (hx : x ∈ P.tips) (hy : y ∈ P.tips) (ne : x ≠ y) :
    ∃ L : X →ₗ[ℝ] ℝ, 0 < L (x-P.v) ∧ L (y-P.v) < 0 := by
  let A := segment ℝ (x-P.v) (P.v-y)
  have miss : (0 : X) ∉ A := by
    rintro ⟨a,b,ha,hb,sum,eq⟩
    have same : a • (x-P.v) = b • (y-P.v) := by
      rw [← neg_sub y P.v,smul_neg,← sub_eq_add_neg] at eq
      exact sub_eq_zero.mp eq
    have ap : 0 < a := by
      refine lt_of_le_of_ne ha ?_
      rintro rfl
      rw [zero_add] at sum
      rw [sum,zero_smul,one_smul] at same
      exact P.tip_ne hy (sub_eq_zero.mp same.symm)
    have bp : 0 < b := by
      refine lt_of_le_of_ne hb ?_
      rintro rfl
      rw [add_zero] at sum
      rw [sum,zero_smul,one_smul] at same
      exact P.tip_ne hx (sub_eq_zero.mp same)
    apply ne
    apply P.tip_ray hx hy (div_pos ap bp)
    rw [div_eq_inv_mul,mul_smul,same,inv_smul_smul₀ bp.ne']
  have cl : IsClosed A := by
    rw [show A = convexHull ℝ {x-P.v,P.v-y} from (convexHull_pair _ _).symm]
    exact (finite_singleton _).insert _ |>.isClosed_convexHull
  obtain ⟨L,u,hu,hL⟩ := geometric_hahn_banach_point_closed (convex_segment _ _) cl miss
  rw [map_zero] at hu
  have lt := hu.trans (hL _ (right_mem_segment _ _ _))
  rw [← neg_sub y P.v,map_neg,neg_pos] at lt
  exact ⟨L.toLinearMap,hu.trans (hL _ (left_mem_segment _ _ _)),lt⟩

def Supports (h : X → ℝ) : Prop :=
  ∀ x ∈ P.tips, ∃ f : X →ₗ[ℝ] ℝ, f (x-P.v) = h x ∧ ∀ y ∈ P.tips, x ≠ y → f (y-P.v) < h y

theorem supports_exist : ∃ h, P.Supports h := by
  classical
  letI := P.tips_finite.to_subtype
  let J := {p : ↥P.tips × ↥P.tips // p.1.val ≠ p.2.val}
  letI := Fintype.ofFinite J
  have sep (p : J) : ∃ L : X →ₗ[ℝ] ℝ, 0 < L (p.val.1.val - P.v) ∧
      L (p.val.2.val - P.v) < 0 :=
    P.separate_tips p.val.1.property p.val.2.property p.property
  choose L hL using sep
  refine ⟨fun y => ∑ j : J, max (L j (y-P.v)) 0,?_⟩
  intro x hx
  let f (j : J) := if 0 < L j (x-P.v) then L j else 0
  refine ⟨∑ j : J, f j,?_,?_⟩
  · rw [LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    by_cases pos : 0 < L j (x-P.v)
    · unfold f; rw [if_pos pos,max_eq_left pos.le]
    · unfold f; rw [if_neg pos,max_eq_right (le_of_not_gt pos),LinearMap.zero_apply]
  · intro y hy ne
    rw [LinearMap.sum_apply]
    refine Finset.sum_lt_sum ?_ ?_
    · intro j _
      unfold f
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
    · let j : J := ⟨(⟨x,hx⟩,⟨y,hy⟩),ne⟩
      have a : 0 < L j (x-P.v) := (hL j).1
      have b : L j (y-P.v) < 0 := (hL j).2
      exact ⟨j,Finset.mem_univ _,by unfold f; rw [if_pos a]; exact b.trans_le (le_max_right _ _)⟩

#print axioms tip_ne
#print axioms tip_ray
#print axioms separate_tips
#print axioms supports_exist

end
end PolyHex.Prescribed.PlanarFan
