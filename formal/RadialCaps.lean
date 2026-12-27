import RadialSweep

/-!
# Extreme subsets of the cap faces of the two reflection layers

On a single support plane the mirror projection determines the ray
scale. This gives injectivity on each patch without assumptions about
the rest of the surface.
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed
noncomputable section

variable {ι : Type*} (P : Supports ι)

private theorem affine_extreme {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V →ᵃ[ℝ] W) (hi : Function.Injective f)
    {S E : Set V} (h : IsExtreme ℝ S E) : IsExtreme ℝ (f '' S) (f '' E) := by
  refine ⟨image_mono h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ line
  rw [← image_openSegment ℝ f] at line
  obtain ⟨w,hw,eq⟩ := line
  have same := hi eq
  subst w
  obtain ⟨l,r⟩ := h.2 hx hy hz hw
  exact ⟨mem_image_of_mem f l,mem_image_of_mem f r⟩

theorem radial_flat_extreme_iff {G E : Set Point} :
    IsExtreme ℝ (flat '' G) (flat '' E) ↔ IsExtreme ℝ G E := by
  refine ⟨fun h => ?_,affine_extreme flat.toLinearMap.toAffineMap flat.injective⟩
  have back : IsExtreme ℝ (flat.symm '' (flat '' G)) (flat.symm '' (flat '' E)) :=
    affine_extreme flat.symm.toLinearMap.toAffineMap flat.symm.injective h
  simpa [image_image] using back

theorem radial_q_injective : Function.Injective (q P) := by
  intro v w eq
  rw [q_center,q_center] at eq
  exact sub_left_inj.mp
    (smul_right_injective Point (by norm_num : (1/2 : ℝ) ≠ 0) (add_left_cancel eq))

theorem radial_q_extreme {G E : Set Point} (h : IsExtreme ℝ G E) :
    IsExtreme ℝ (q P '' G) (q P '' E) := by
  have eq : q P = (AffineMap.homothety ((0,P.η) : Point) (1/2 : ℝ) : Point → Point) := by
    funext v
    rw [q_center,add_comm]
    rfl
  have inj := radial_q_injective P
  rw [eq] at inj ⊢
  exact affine_extreme _ inj h

private theorem radial_den {v : Point} (up : 0 ≤ v.2) :
    k₀ P v * (3 * P.η + v.2) = P.η := by
  exact div_mul_cancel₀ _ (ne_of_gt (by linarith only [P.pos,up]))

theorem radial_scale (i : ι) {v : Point} (face : P.n i v.1 + P.a i * v.2 = P.c i)
    (up : 0 ≤ v.2) :
    P.n i (r P v) + P.a i * P.η = k₀ P v * (P.c i + P.a i * (3 * P.η)) := by
  rw [r,map_smul,smul_eq_mul,← face]
  have hm := congrArg (fun x : ℝ => P.a i * x) (radial_den P up)
  dsimp only at hm
  linarith only [hm]

theorem radial_r_inj {G : Set Point} (i : ι)
    (face : ∀ v ∈ G, P.n i v.1 + P.a i * v.2 = P.c i) (up : ∀ v ∈ G, 0 ≤ v.2) :
    InjOn (r P) G := by
  intro v hv w hw eq
  have fac : 0 < P.c i + P.a i * (3 * P.η) :=
    add_pos_of_pos_of_nonneg ((mul_nonneg P.pos.le (P.up i)).trans_lt (P.inside i))
      (mul_nonneg (P.up i) (mul_nonneg (by norm_num) P.pos.le))
  have scale : k₀ P v = k₀ P w := by
    apply mul_right_cancel₀ fac.ne'
    rw [← radial_scale P i (face v hv) (up v hv),← radial_scale P i (face w hw) (up w hw),eq]
  have nz : k₀ P v ≠ 0 :=
    (div_pos P.pos (by linarith only [P.pos,up v hv] : 0 < 3 * P.η + v.2)).ne'
  apply Prod.ext
  · rw [r,r,← scale] at eq
    exact smul_right_injective Plane nz eq
  · have den := radial_den P (up w hw)
    rw [← scale] at den
    exact add_left_cancel (mul_left_cancel₀ nz ((radial_den P (up v hv)).trans den.symm))

theorem radial_r_extreme {G E : Set Point} (i : ι)
    (face : ∀ v ∈ G, P.n i v.1 + P.a i * v.2 = P.c i) (up : ∀ v ∈ G, 0 ≤ v.2)
    (cv : Convex ℝ G) (h : IsExtreme ℝ G E) :
    IsExtreme ℝ ((fun v => (r P v,(0 : ℝ))) '' G) ((fun v => (r P v,(0 : ℝ))) '' E) := by
  have pos : Projection.PositiveOn (rBlock P) (flat '' G) := by
    rintro _ ⟨v,hv,rfl⟩
    rw [rBlock_den]
    linarith only [P.pos,up v hv]
  have inj : InjOn (Projection.F (rBlock P)) (flat '' G) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ eq
    rw [rBlock_flat,rBlock_flat] at eq
    exact congrArg flat (radial_r_inj P i face up hx hy (congrArg Prod.fst (flat.injective eq)))
  have cf : Convex ℝ (flat '' G) := cv.linear_image flat.toLinearMap
  apply radial_flat_extreme_iff.mp
  rw [flat_r_image,flat_r_image]
  exact (Projection.image_isExtreme_iff pos inj cf (image_mono h.1)).mpr
    (radial_flat_extreme_iff.mpr h)

variable (g : Quad) (i : ι)
  (face : ∀ v ∈ flat.symm '' g.body, P.n i v.1 + P.a i * v.2 = P.c i)
  (up : ∀ v ∈ flat.symm '' g.body, 0 ≤ v.2)
  {E : Set Point} (h : IsExtreme ℝ (flat.symm '' g.body) E)

include h

theorem solidA_g :
    IsExtreme ℝ (solidA P g i face).cell.body (flat '' E) := by
  apply ((solidA P g i face).facet 4).1.2.2.2.trans
  rw [solidA_bottom,← flat_radial_patch g]
  exact radial_flat_extreme_iff.mpr h

theorem solidA_q :
    IsExtreme ℝ (solidA P g i face).cell.body (flat '' (q P '' E)) := by
  apply ((solidA P g i face).facet 5).1.2.2.2.trans
  rw [solidA_top]
  exact radial_flat_extreme_iff.mpr (radial_q_extreme P h)

theorem solidB_q :
    IsExtreme ℝ (solidB P g i face up).cell.body (flat '' (q P '' E)) := by
  apply ((solidB P g i face up).facet 4).1.2.2.2.trans
  rw [solidB_bottom]
  exact radial_flat_extreme_iff.mpr (radial_q_extreme P h)

theorem solidB_r :
    IsExtreme ℝ (solidB P g i face up).cell.body
      (flat '' ((fun v => (r P v,(0 : ℝ))) '' E)) := by
  apply ((solidB P g i face up).facet 5).1.2.2.2.trans
  rw [solidB_top]
  exact radial_flat_extreme_iff.mpr (radial_r_extreme P i face up (radial_convex g) h)

include face

theorem layerA_g_extreme :
    IsExtreme ℝ (layerA P (flat.symm '' g.body)) E := by
  apply radial_flat_extreme_iff.mp
  rw [← solidA_body P g i face]
  exact solidA_g P g i face h

theorem layerA_q_extreme :
    IsExtreme ℝ (layerA P (flat.symm '' g.body)) (q P '' E) := by
  apply radial_flat_extreme_iff.mp
  rw [← solidA_body P g i face]
  exact solidA_q P g i face h

include up

theorem layerB_q_extreme :
    IsExtreme ℝ (layerB P (flat.symm '' g.body)) (q P '' E) := by
  apply radial_flat_extreme_iff.mp
  rw [← solidB_body P g i face up]
  exact solidB_q P g i face up h

theorem layerB_r_extreme :
    IsExtreme ℝ (layerB P (flat.symm '' g.body)) ((fun v => (r P v,(0 : ℝ))) '' E) := by
  apply radial_flat_extreme_iff.mp
  rw [← solidB_body P g i face up]
  exact solidB_r P g i face up h

#print axioms radial_flat_extreme_iff
#print axioms radial_q_injective
#print axioms radial_q_extreme
#print axioms radial_scale
#print axioms radial_r_inj
#print axioms radial_r_extreme
#print axioms solidA_g
#print axioms solidA_q
#print axioms solidB_q
#print axioms solidB_r
#print axioms layerA_g_extreme
#print axioms layerA_q_extreme
#print axioms layerB_q_extreme
#print axioms layerB_r_extreme

end
end PolyHex.Reflection
