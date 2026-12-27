import BeltHull
import RadialSolid

/-!
# Six supporting planes for the reflected belt

The two endpoints constitute a basis of the horizontal plane. The
sum of the two coordinates is the scale in the radial quadrilateral.
Its four inequalities give the lateral faces. The two coordinates
themselves cut out the two end faces.
-/
namespace PolyHex.Reflection
open Set HexSupport Prescribed
open Cubical (X Corner)
noncomputable section
variable {ι : Type*} (P : Supports ι)

def beltEnd (v : Plane) : Fin 4 → X := flat ∘ beltPoint P v

variable {v w : Plane} (h : LinearIndependent ℝ ![v,w])

include h in
private theorem belt_dual :
    ∃ L M : Plane →ₗ[ℝ] ℝ, L v = 1 ∧ L w = 0 ∧ M v = 0 ∧ M w = 1 := by
  let B := basisOfLinearIndependentOfCardEqFinrank h (Module.finrank_pi ℝ (ι := Fin 2)).symm
  have e : ⇑B = ![v,w] := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have left : B 0 = v := congrFun e 0
  have right : B 1 = w := congrFun e 1
  refine ⟨B.coord 0,B.coord 1,?_⟩
  rw [← left,← right]
  simp [Basis.coord_apply,Basis.repr_self_apply]

private theorem belt_on : ∀ f : Fin 4, ∀ u : Corner,
    On f.castSucc.castSucc u ↔ index u = beltEdge f ∨ index u = beltEdge f + 1 := by
  decide

include h in
theorem beltPlanes : Nonempty (Planes (stack (beltEnd P v) (beltEnd P w))) := by
  obtain ⟨L,M,lv,lw,mv,mw⟩ := belt_dual h
  let horiz := (LinearMap.fst ℝ Plane ℝ).comp flat.symm.toLinearMap
  let height := (LinearMap.snd ℝ Plane ℝ).comp flat.symm.toLinearMap
  let profile := (L.comp horiz + M.comp horiz).prod height
  have coord (F : Plane →ₗ[ℝ] ℝ) (a : Plane) (i : Fin 4) :
      F.comp horiz (beltEnd P a i) = (beltProfile P i).1 * F a := by
    change F (flat.symm (flat (beltPoint P a i))).1 = _
    rw [LinearEquiv.symm_apply_apply,beltPoint_apply]
    exact map_smul F _ _
  have atEnd (a : Plane) (sum : L a + M a = 1) (i : Fin 4) :
      profile (beltEnd P a i) = beltProfile P i := by
    apply Prod.ext
    · change L.comp horiz (beltEnd P a i) + M.comp horiz (beltEnd P a i) = _
      rw [coord,coord,← mul_add,sum,mul_one]
    · change (flat.symm (flat (beltPoint P a i))).2 = _
      rw [LinearEquiv.symm_apply_apply,beltPoint_apply]
  let verts := stack (beltEnd P v) (beltEnd P w)
  have project (u : Corner) : profile (verts u) = beltProfile P (index u) := by
    unfold verts stack
    split
    · exact atEnd w (by rw [lw,mw,zero_add]) _
    · exact atEnd v (by rw [lv,mv,add_zero]) _
  have pos (i : Fin 4) : 0 < (beltProfile P i).1 :=
    beltDomain_pos P (beltProfile_mem P i)
  have row (f : Fin 6) : ∃ F : X →ₗ[ℝ] ℝ, ∃ c : ℝ,
      (∀ u, On f u → F (verts u) = c) ∧ (∀ u, ¬ On f u → c < F (verts u)) := by
    by_cases lo : f = 4
    · subst f
      refine ⟨M.comp horiz,0,?_,?_⟩
      · intro u hon
        unfold verts
        rw [stack,if_neg ((by decide : ∀ u, On 4 u → u.2.2 ≠ true) u hon),coord,mv,mul_zero]
      · intro u off
        unfold verts
        rw [stack,if_pos ((by decide : ∀ u, ¬ On 4 u → u.2.2 = true) u off),coord,mw,mul_one]
        exact pos _
    by_cases hi : f = 5
    · subst f
      refine ⟨L.comp horiz,0,?_,?_⟩
      · intro u hon
        unfold verts
        rw [stack,if_pos ((by decide : ∀ u, On 5 u → u.2.2 = true) u hon),coord,lw,mul_zero]
      · intro u off
        unfold verts
        rw [stack,if_neg ((by decide : ∀ u, ¬ On 5 u → u.2.2 ≠ true) u off),coord,lv,mul_one]
        exact pos _
    obtain ⟨g,rfl⟩ := (by decide : ∀ f : Fin 6, f ≠ 4 → f ≠ 5 →
      ∃ g : Fin 4, f = g.castSucc.castSucc) f lo hi
    refine ⟨(beltCut P g).comp profile,beltRhs P g,?_,?_⟩
    · intro u hon
      rw [LinearMap.comp_apply,project]
      simpa only [if_pos ((belt_on g u).mp hon)] using beltProfile_support P g (index u)
    · intro u off
      rw [LinearMap.comp_apply,project]
      simpa only [if_neg (mt (belt_on g u).mpr off)] using beltProfile_support P g (index u)
  choose F c eq strict using row
  exact ⟨⟨F,c,eq,strict⟩⟩

def beltHex : SolidHex := (Classical.choice (beltPlanes P h)).certified

theorem beltHex_body :
    (beltHex P h).cell.body = flat '' beltBody P (segment ℝ v w) := by
  rw [belt_hull]
  change body (stack (beltEnd P v) (beltEnd P w)) = flat.toLinearMap '' _
  rw [stack_body,LinearMap.image_convexHull,image_union,convexHull_convexHull_union_left,
    convexHull_convexHull_union_right,beltEnd,beltEnd,range_comp,range_comp]
  rfl

theorem beltHex_corner (u : Corner) :
    (beltHex P h).cell.corner u = stack (beltEnd P v) (beltEnd P w) u := rfl

private theorem beltEnd_hull (a : Plane) :
    convexHull ℝ (range (beltEnd P a)) = flat '' beltBody P {a} := by
  rw [belt_singleton]
  change _ = flat.toLinearMap '' _
  rw [LinearMap.image_convexHull,beltEnd,range_comp]
  rfl

theorem beltHex_bottom : ((beltHex P h).face 4).body = flat '' beltBody P {v} :=
  (stack_base (beltEnd P v) (beltEnd P w)).trans (beltEnd_hull P v)

theorem beltHex_top : ((beltHex P h).face 5).body = flat '' beltBody P {w} :=
  (stack_top (beltEnd P v) (beltEnd P w)).trans (beltEnd_hull P w)

theorem beltHex_lateral (i : Fin 4) :
    ((beltHex P h).face (Radial.lateral i)).body =
      convexHull ℝ (segment ℝ (beltEnd P v i) (beltEnd P v (i+1)) ∪
        segment ℝ (beltEnd P w i) (beltEnd P w (i+1))) :=
  Radial.stack_lateral _ _ _

theorem beltHex_rib (i : Fin 4) :
    IsExtreme ℝ (beltHex P h).cell.body (segment ℝ (beltEnd P v i) (beltEnd P w i)) :=
  Radial.stack_rib _ _ (Classical.choice (beltPlanes P h)) i

#print axioms beltEnd
#print axioms beltPlanes
#print axioms beltHex
#print axioms beltHex_body
#print axioms beltHex_corner
#print axioms beltHex_bottom
#print axioms beltHex_top
#print axioms beltHex_lateral
#print axioms beltHex_rib
end
end PolyHex.Reflection
