import WedgeData
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
  One-sided neighborhoods of the diagonal crossing of a genuine quadrilateral.
  A functional vanishing on the base is chosen before the convex set. For
  each witness off the plane, continuous coordinates in the two base directions
  and the witness direction give a neighborhood on the corresponding side.
-/

namespace PolyHex.QuadWedge
open Cubical Prescribed Set
noncomputable section

private theorem vertex (g : Quad) (i : Fin 4) : g.v i ∈ g.body := (g.corners i).1

private theorem body_convex (g : Quad) : Convex ℝ g.body := convex_convexHull ℝ _

private theorem segment_of_multiple {x y z : X} {a : ℝ}
    (h : a • (y - z) = x - z) (ha : 0 ≤ a) (hb : a ≤ 1) :
    x ∈ segment ℝ z y := by
  rw [segment_eq_image']
  exact ⟨a,⟨ha,hb⟩,by dsimp only; rw [h,add_sub_cancel]⟩

private theorem between_of_negative {x y z : X} {a : ℝ}
    (h : a • (y - z) = x - z) (ha : a < 0) : z ∈ segment ℝ x y := by
  have hp : 0 < 1 - a := by linarith
  have he : x - y = (1 - a) • (z - y) := by
    funext i
    have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith only [hi]
  rw [segment_symm, segment_eq_image']
  refine ⟨(1-a)⁻¹, ⟨(inv_pos.mpr hp).le, (inv_le_one₀ hp).mpr (by linarith)⟩, ?_⟩
  dsimp only
  rw [he,inv_smul_smul₀ hp.ne',add_sub_cancel]

/-- The first diagonal does not meet the first edge at an internal point
    of the diagonal. Otherwise the edge would contain a third extreme vertex. -/
theorem crossing_off_edge (g : Quad) (z : X)
    (h02 : z ∈ openSegment ℝ (g.v 0) (g.v 2)) :
    z ∉ segment ℝ (g.v 0) (g.v 1) := by
  intro hz
  have hE : IsExtreme ℝ g.body (segment ℝ (g.v 0) (g.v 1)) := g.sides 0
  have h₂ := (hE.2 (vertex g 0) (vertex g 2) hz h02).2
  have he := (mem_extremePoints_iff_forall_segment.mp (g.corners 2)).2
    _ (vertex g 0) _ (vertex g 1) h₂
  rcases he with he|he
  · exact (by decide : (0:Fin 4) ≠ 2) (g.inj he)
  · exact (by decide : (1:Fin 4) ≠ 2) (g.inj he)

def directions (g : Quad) (z : X) : Fin 2 → X := ![g.v 0 - z,g.v 1 - z]

/-- The two adjacent corner directions at the crossing span a plane. -/
theorem independent (g : Quad) (z : X)
    (h02 : z ∈ openSegment ℝ (g.v 0) (g.v 2)) :
    LinearIndependent ℝ (directions g z) := by
  have hz := (body_convex g).segment_subset (vertex g 0) (vertex g 2)
    (openSegment_subset_segment ℝ _ _ h02)
  have hsep := crossing_off_edge g z h02
  have h₀ : z ≠ g.v 0 := fun he => hsep (he.symm ▸ left_mem_segment ℝ _ _)
  have h₁ : z ≠ g.v 1 := fun he => hsep (he.symm ▸ right_mem_segment ℝ _ _)
  have hne : g.v 0 ≠ g.v 1 := g.inj.ne (by decide)
  refine linearIndependent_fin2.mpr ⟨sub_ne_zero.mpr h₁.symm,?_⟩
  intro a ha
  change a • (g.v 1 - z) = g.v 0 - z at ha
  rcases lt_or_ge a 0 with h|h
  · exact hsep (between_of_negative ha h)
  rcases le_or_gt a 1 with hu|hu
  · have he := (mem_extremePoints_iff_forall_segment.mp (g.corners 0)).2
      _ hz _ (vertex g 1) (segment_of_multiple ha h hu)
    exact he.elim h₀ hne.symm
  · have hp : 0 < a := one_pos.trans hu
    have hi : a⁻¹ • (g.v 0 - z) = g.v 1 - z := by rw [← ha, inv_smul_smul₀ hp.ne']
    have he := (mem_extremePoints_iff_forall_segment.mp (g.corners 1)).2 _ hz _ (vertex g 0)
      (segment_of_multiple hi (inv_pos.mpr hp).le ((inv_le_one₀ hp).mpr hu.le))
    exact he.elim h₁ hne

private theorem basis_exists {u v w : X}
    (h : LinearIndependent ℝ (Fin.cons (α := fun _ : Fin 3 => X) w ![u,v])) :
    ∃ B : Basis (Fin 3) ℝ X, B 0 = w ∧ B 1 = u ∧ B 2 = v := by
  let B := basisOfLinearIndependentOfCardEqFinrank h
    (Module.finrank_pi ℝ (ι := Fin 3)).symm
  have he : ⇑B = Fin.cons (α := fun _ : Fin 3 => X) w ![u,v] :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  exact ⟨B,congrFun he 0,congrFun he 1,congrFun he 2⟩

private theorem normal_exists {u v : X} (hi : LinearIndependent ℝ ![u,v]) :
    ∃ L : X →ₗ[ℝ] ℝ, L ≠ 0 ∧ L u = 0 ∧ L v = 0 := by
  have hdim : 2 < Module.finrank ℝ X := by
    change 2 < Module.finrank ℝ (Fin 3 → ℝ)
    rw [Module.finrank_pi, Fintype.card_fin]
    decide
  obtain ⟨w,hw⟩ := exists_linearIndependent_cons_of_lt_finrank hi hdim
  obtain ⟨B,_,hu,hv⟩ := basis_exists hw
  refine ⟨B.coord 0,?_,?_,?_⟩
  · intro he
    have h := LinearMap.congr_fun he (B 0)
    simp only [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_same, LinearMap.zero_apply,
      one_ne_zero] at h
  · rw [← hu, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]
  · rw [← hv, Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne (by decide)]

private theorem witness_basis {u v w : X} (hi : LinearIndependent ℝ ![u,v])
    {L : X →ₗ[ℝ] ℝ} (hu : L u = 0) (hv : L v = 0) (hw : 0 < L w) :
    ∃ B : Basis (Fin 3) ℝ X, B 0 = w ∧ B 1 = u ∧ B 2 = v := by
  have hker : Submodule.span ℝ (range ![u,v]) ≤ LinearMap.ker L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    fin_cases i
    · exact hu
    · exact hv
  exact basis_exists (hi.fin_cons (fun h => hw.ne' (LinearMap.mem_ker.mp (hker h))))

private theorem opposite_level {z v w : X} {L : X →ₗ[ℝ] ℝ}
    (hz : z ∈ openSegment ℝ v w) (hv : L v = L z) : L w = L z := by
  obtain ⟨a,b,_,hb,hab,he⟩ := hz
  have h := congrArg L he
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,hv] at h
  apply mul_left_cancel₀ hb.ne'
  linarith only [h, congrArg (fun r => r * L z) hab]

private theorem on_plane (g : Quad) (z : X)
    (h02 : z ∈ openSegment ℝ (g.v 0) (g.v 2))
    (h13 : z ∈ openSegment ℝ (g.v 1) (g.v 3))
    {L : X →ₗ[ℝ] ℝ} (h₀ : L (g.v 0 - z) = 0) (h₁ : L (g.v 1 - z) = 0) :
    ∀ x ∈ g.body, L (x-z) = 0 := by
  rw [map_sub, sub_eq_zero] at h₀ h₁
  have hs : range g.v ⊆ {x | L x = L z} := by
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact h₀
    · exact h₁
    · exact opposite_level h02 h₀
    · exact opposite_level h13 h₁
  have hc : Convex ℝ {x | L x = L z} := by
    intro x hx y hy a b _ _ hab
    change L x = L z at hx
    change L y = L z at hy
    change L (a • x + b • y) = L z
    rw [map_add, map_smul, map_smul, hx, hy, ← add_smul, hab, one_smul]
  intro x hx
  rw [map_sub, sub_eq_zero]
  exact convexHull_min hs hc hx

/-- A small signed multiple of the displacement to either endpoint stays
    inside the diagonal, since the crossing is internal. -/
private theorem along {v w z : X} (hz : z ∈ openSegment ℝ v w) :
    ∃ I : Set ℝ, IsOpen I ∧ 0 ∈ I ∧ ∀ t ∈ I, z + t • (v-z) ∈ segment ℝ v w := by
  obtain ⟨a,b,ha,hb,hab,he⟩ := hz
  let I := {t : ℝ | 0 < (1-t)*a + t} ∩ Iio 1
  have hI : IsOpen I :=
    (isOpen_lt continuous_const
      (((continuous_const.sub continuous_id).mul continuous_const).add continuous_id)).inter isOpen_Iio
  refine ⟨I,hI,⟨by simp [ha],by simp⟩,?_⟩
  intro t ht
  refine ⟨(1-t)*a+t, (1-t)*b, le_of_lt ht.1,
    (mul_pos (sub_pos.mpr ht.2) hb).le, ?_, ?_⟩
  · linarith only [hab,congrArg (fun r => t*r) hab]
  · rw [← he]
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Rescale the basis coordinates by three so the candidate point becomes
    the arithmetic mean of one point on each of the three axes. -/
private def scale (B : Basis (Fin 3) ℝ X) (z : X) (i : Fin 3) (x : X) : ℝ :=
  3 * B.coord i (x - z)

private theorem scale_continuous (B : Basis (Fin 3) ℝ X) (z : X) (i : Fin 3) :
    Continuous (scale B z i) :=
  continuous_const.mul ((B.coord i).continuous_on_pi.comp (continuous_id.sub continuous_const))

private theorem coords (B : Basis (Fin 3) ℝ X) (y : X) :
    B.coord 0 y • B 0 + B.coord 1 y • B 1 + B.coord 2 y • B 2 = y := by
  simpa only [Basis.coord_apply, Fin.sum_univ_three] using B.sum_repr y

private theorem sign_first (B : Basis (Fin 3) ℝ X) (z x : X) {L : X →ₗ[ℝ] ℝ}
    (hp : 0 < L (B 0)) (hu : L (B 1) = 0) (hv : L (B 2) = 0)
    (hx : 0 ≤ L (x-z)) : 0 ≤ scale B z 0 x := by
  have h := congrArg L (coords B (x-z))
  rw [map_add, map_add, map_smul, map_smul, map_smul, hu, hv,
    smul_zero, smul_zero, add_zero, add_zero, smul_eq_mul] at h
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 3)
  exact (nonneg_of_mul_nonneg_left (hx.trans_eq h.symm) hp)

private theorem mean_mem {C : Set X} (hc : Convex ℝ C) (B : Basis (Fin 3) ℝ X) (z x : X)
    (h : ∀ i, z + scale B z i x • B i ∈ C) : x ∈ C := by
  let p := fun i => z + scale B z i x • B i
  have hm : (∑ i : Fin 3, (1/3:ℝ) • p i) ∈ C :=
    hc.sum_mem (w := fun _ => 1/3) (z := p) (fun _ _ => by norm_num)
      (by rw [Fin.sum_univ_three]; norm_num) (fun i _ => h i)
  have he : (∑ i : Fin 3, (1/3:ℝ) • p i) = x := by
    funext j
    have hcoord := congrFun (coords B (x-z)) j
    simp only [Fin.sum_univ_three, p, scale, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul] at hcoord ⊢
    linarith only [hcoord]
  exact he ▸ hm

/-- A point on the chosen side supplies the third direction. The open set is
    the intersection of three coordinate neighborhoods of the crossing. -/
theorem side_of_normal (g : Quad) (z : X)
    (h02 : z ∈ openSegment ℝ (g.v 0) (g.v 2))
    (h13 : z ∈ openSegment ℝ (g.v 1) (g.v 3))
    {L : X →ₗ[ℝ] ℝ} (h₀ : L (g.v 0 - z) = 0) (h₁ : L (g.v 1 - z) = 0) :
    Side g z L := by
  intro C hc hsub p hp hpos
  obtain ⟨B,hB₀,hB₁,hB₂⟩ := witness_basis (u := g.v 0 - z) (v := g.v 1 - z)
    (independent g z h02) h₀ h₁ hpos
  obtain ⟨I,hI,hi,hIseg⟩ := along h02
  obtain ⟨J,hJ,hj,hJseg⟩ := along h13
  let U := (scale B z 0 ⁻¹' Iio 1) ∩ (scale B z 1 ⁻¹' I) ∩ (scale B z 2 ⁻¹' J)
  have hopen : IsOpen U :=
    ((isOpen_Iio.preimage (scale_continuous B z 0)).inter
      (hI.preimage (scale_continuous B z 1))).inter (hJ.preimage (scale_continuous B z 2))
  have hz : z ∈ C := hc.segment_subset (hsub (vertex g 0)) (hsub (vertex g 2))
    (openSegment_subset_segment ℝ _ _ h02)
  have hsmall (i : Fin 3) : scale B z i z = 0 := by simp [scale]
  refine ⟨U,hopen,?_,?_⟩
  · exact ⟨⟨by rw [mem_preimage,hsmall]; simp,
      by rw [mem_preimage,hsmall]; exact hi⟩,by rw [mem_preimage,hsmall]; exact hj⟩
  · intro x hx hxL
    have hsign : 0 ≤ scale B z 0 x :=
      sign_first B z x (L := L) (by rw [hB₀]; exact hpos)
        (by rw [hB₁]; exact h₀) (by rw [hB₂]; exact h₁) hxL
    have hzero : z + scale B z 0 x • B 0 ∈ C := by
      rw [hB₀]
      apply hc.segment_subset hz hp
      rw [segment_eq_image']
      exact ⟨_,⟨hsign,le_of_lt (show scale B z 0 x < 1 from hx.1.1)⟩,rfl⟩
    have hone : z + scale B z 1 x • B 1 ∈ C := by
      rw [hB₁]
      exact hc.segment_subset (hsub (vertex g 0)) (hsub (vertex g 2)) (hIseg _ hx.1.2)
    have htwo : z + scale B z 2 x • B 2 ∈ C := by
      rw [hB₂]
      exact hc.segment_subset (hsub (vertex g 1)) (hsub (vertex g 3)) (hJseg _ hx.2)
    apply mean_mem hc B z x
    intro i
    fin_cases i
    · exact hzero
    · exact hone
    · exact htwo

/-- One nonzero functional for the entire base, working on either side and
    for every convex set containing the quadrilateral. -/
theorem wedge (g : Quad) (z : X)
    (h02 : z ∈ openSegment ℝ (g.v 0) (g.v 2))
    (h13 : z ∈ openSegment ℝ (g.v 1) (g.v 3)) :
    ∃ L : X →ₗ[ℝ] ℝ, L ≠ 0 ∧ (∀ x ∈ g.body, L (x-z) = 0) ∧
      Side g z L ∧ Side g z (-L) := by
  obtain ⟨L,hL,h₀,h₁⟩ := normal_exists (u := g.v 0 - z) (v := g.v 1 - z)
    (independent g z h02)
  refine ⟨L,hL,on_plane g z h02 h13 h₀ h₁,side_of_normal g z h02 h13 h₀ h₁,?_⟩
  exact side_of_normal g z h02 h13 (by rw [LinearMap.neg_apply,h₀,neg_zero])
    (by rw [LinearMap.neg_apply,h₁,neg_zero])

#print axioms crossing_off_edge
#print axioms independent
#print axioms side_of_normal
#print axioms wedge

end
end PolyHex.QuadWedge
