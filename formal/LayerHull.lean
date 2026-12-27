import ReflectionSpace

/-!
# The two reflected layers as convex hulls of their end sections

On a common ray the interpolation parameter is affine. Across two
rays the parameters act as positive homogeneous weights before one
returns to the base. A convex condition on the pair of the parameter
and the output position permits a variable first section.
-/
namespace PolyHex.Reflection
open Set
noncomputable section
variable {ι : Type*} (P : Supports ι)

private theorem interp_ray (d e k l : ℝ) (v : Point) {a b : ℝ} (tot : a+b=1) :
    a • ray d e k v + b • ray d e l v = ray d e (a*k+b*l) v := by
  apply Prod.ext
  · change a • k • v.1 + b • l • v.1 = (a*k+b*l) • v.1
    rw [add_smul,smul_smul,smul_smul]
  · change a * (e+k*(v.2-d)) + b * (e+l*(v.2-d)) = e + (a*k+b*l)*(v.2-d)
    linear_combination e * tot

theorem mix_ray (d e k l : ℝ) (v w : Point) {a b : ℝ} (tot : a+b=1)
    (nz : a*k + b*l ≠ 0) :
    ray d e (a*k+b*l) ((a*k/(a*k+b*l)) • v + (b*l/(a*k+b*l)) • w) =
      a • ray d e k v + b • ray d e l w := by
  apply Prod.ext
  · change (a*k+b*l) • ((a*k/(a*k+b*l)) • v.1 + (b*l/(a*k+b*l)) • w.1) =
      a • k • v.1 + b • l • w.1
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz,
      smul_smul,smul_smul]
  · change e + (a*k+b*l) * (a*k/(a*k+b*l)*v.2 + b*l/(a*k+b*l)*w.2-d) =
      a * (e+k*(v.2-d)) + b * (e+l*(w.2-d))
    rw [mul_sub,mul_add,← mul_assoc,← mul_assoc _ _ w.2,mul_div_cancel₀ _ nz,
      mul_div_cancel₀ _ nz]
    linear_combination -e * tot

private theorem sweep_hull (d e top : ℝ) (low : Point → ℝ) {G : Set Point}
    (cv : Convex ℝ G) (size : ∀ v ∈ G, 0 < low v ∧ low v ≤ top)
    (cut : Set (ℝ × Point)) (cc : Convex ℝ cut)
    (character : ∀ v ∈ G, ∀ k, low v ≤ k ↔ (k,ray d e k v) ∈ cut) :
    sweep d e (fun v => Icc (low v) top) G =
      convexHull ℝ (ray d e top '' G ∪ (fun v => ray d e (low v) v) '' G) := by
  have convex : Convex ℝ (sweep d e (fun v => Icc (low v) top) G) := by
    rintro _ ⟨v,hv,k,hk,rfl⟩ _ ⟨w,hw,l,hl,rfl⟩ a b ha hb tot
    have kp := (size v hv).1.trans_le hk.1
    have lp := (size w hw).1.trans_le hl.1
    have pos : 0 < a*k+b*l := by
      rcases ha.eq_or_lt with eq|pa
      · have eqb : b = 1 := by linarith only [eq,tot]
        simpa only [← eq,eqb,zero_mul,one_mul,zero_add] using lp
      · exact add_pos_of_pos_of_nonneg (mul_pos pa kp) (mul_nonneg hb lp.le)
    have base := cv hv hw (div_nonneg (mul_nonneg ha kp.le) pos.le)
      (div_nonneg (mul_nonneg hb lp.le) pos.le) (by rw [← add_div,div_self pos.ne'])
    have comb := mix_ray d e k l v w tot pos.ne'
    refine ⟨_,base,_,⟨(character _ base _).mpr ?_,?_⟩,comb⟩
    · rw [comb]
      exact cc ((character v hv k).mp hk.1) ((character w hw l).mp hl.1) ha hb tot
    · calc
        _ ≤ a*top+b*top := add_le_add (mul_le_mul_of_nonneg_left hk.2 ha)
          (mul_le_mul_of_nonneg_left hl.2 hb)
        _ = top := by rw [← add_mul,tot,one_mul]
  refine Subset.antisymm ?_ (convexHull_min ?_ convex)
  · rintro _ ⟨v,hv,k,hk,rfl⟩
    change k ∈ Icc (low v) top at hk
    rw [← segment_eq_Icc (size v hv).2] at hk
    obtain ⟨a,b,ha,hb,tot,rfl⟩ := hk
    simp only [smul_eq_mul]
    rw [← interp_ray _ _ _ _ _ tot]
    let ends : Set Point := ray d e top '' G ∪ (fun v => ray d e (low v) v) '' G
    have bot : ray d e (low v) v ∈ ends := Or.inr ⟨v,hv,rfl⟩
    have cap : ray d e top v ∈ ends := Or.inl ⟨v,hv,rfl⟩
    exact convex_convexHull ℝ ends (subset_convexHull ℝ ends bot)
      (subset_convexHull ℝ ends cap) ha hb tot
  · rintro _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
    · exact ⟨v,hv,top,⟨(size v hv).2,le_rfl⟩,rfl⟩
    · exact ⟨v,hv,low v,⟨le_rfl,(size v hv).2⟩,rfl⟩

theorem layerA_hull {G : Set Point} (cv : Convex ℝ G) :
    layerA P G = convexHull ℝ (G ∪ q P '' G) := by
  have eq : ray P.η P.η 1 = id := by
    funext v
    simp [ray]
  have h := sweep_hull P.η P.η 1 (fun _ => 1/2) cv (by intros; norm_num)
    _ (convex_halfSpace_ge (LinearMap.fst ℝ ℝ Point).isLinear (1/2)) (fun _ _ _ => Iff.rfl)
  rw [eq,image_id] at h
  exact h

theorem layerB_hull {G : Set Point} (cv : Convex ℝ G) (up : ∀ v ∈ G, 0 ≤ v.2) :
    layerB P G = convexHull ℝ (q P '' G ∪ (fun v => (r P v,(0:ℝ))) '' G) := by
  have pos (v : Point) (hv : v ∈ G) : 0 < 3*P.η+v.2 := by linarith only [P.pos,up v hv]
  have sizes : ∀ v ∈ G, 0 < k₀ P v ∧ k₀ P v ≤ 1/2 := by
    intro v hv
    exact ⟨div_pos P.pos (pos v hv),(div_le_iff₀ (pos v hv)).mpr (by linarith only [P.pos,up v hv])⟩
  let hgt := (LinearMap.snd ℝ Plane ℝ).comp (LinearMap.snd ℝ ℝ Point)
  have h := sweep_hull (-3*P.η) (-P.η) (1/2) (k₀ P) cv sizes _
    (convex_halfSpace_ge hgt.isLinear 0) (by
      intro v hv k
      change P.η/(3*P.η+v.2) ≤ k ↔ 0 ≤ -P.η + k*(v.2 - -3*P.η)
      rw [div_le_iff₀ (pos v hv)]
      constructor <;> intro hz <;> linarith only [hz])
  have eq : ray (-3*P.η) (-P.η) (1/2) = q P := funext (fun v => (q_eq P v).2.symm)
  rw [eq,Set.EqOn.image_eq (f₁ := fun v => ray (-3*P.η) (-P.η) (k₀ P v) v)
    (f₂ := fun v => (r P v,(0:ℝ))) (s := G) (fun v hv => r_eq P (up v hv))] at h
  exact h

#print axioms mix_ray
#print axioms layerA_hull
#print axioms layerB_hull
end
end PolyHex.Reflection
