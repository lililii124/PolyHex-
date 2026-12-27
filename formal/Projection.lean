import RealWeights
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Tactic.Ring

/-!
  Positive projective changes of chart in real three-space (§§4 and 7).
  The underlying four-coordinate lift and projection agree with RealWeights.
  Segment and hull identities require positivity alone. The face and contact
  results additionally use injectivity on the original cell complex.
-/

namespace PolyHex.Projection

noncomputable section
open Set
open RealWeights (lift lift_coord lift_last lift_of_projection project)

abbrev X := RealWeights.Point
abbrev H := RealWeights.HPoint
abbrev Hom := RealWeights.MatrixMap
abbrev D := RealWeights.denominator
abbrev F := RealWeights.image

def PositiveOn (M : Hom) (s : Set X) : Prop := ∀ ⦃x⦄, x ∈ s → 0 < D M x

/- The 3+1 block form of a homogeneous map. -/

private def head3 (p : H) : X := fun i => p i.castSucc
private def join (x : X) (t : ℝ) : H := Fin.snoc (α := fun _ : Fin 4 => ℝ) x t

private theorem join_last (x : X) (t : ℝ) : join x t 3 = t :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) t x

private theorem join_coord (x : X) (t : ℝ) (i : Fin 3) : join x t i.castSucc = x i :=
  Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) t x i

private theorem head_lift (x : X) : head3 (lift x) = x := funext (lift_coord x)

private theorem join_add (x y : X) (a b : ℝ) :
    join (x + y) (a + b) = join x a + join y b := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change join (x + y) (a + b) 3 = join x a 3 + join y b 3
    rw [join_last, join_last, join_last]
  · simp only [Pi.add_apply, join_coord]

private theorem join_smul (c : ℝ) (x : X) (a : ℝ) :
    join (c • x) (c * a) = c • join x a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change join (c • x) (c * a) 3 = c * join x a 3
    rw [join_last, join_last]
  · simp only [Pi.smul_apply, join_coord]

def block (A : X →ₗ[ℝ] X) (b : X) (ℓ : X →ₗ[ℝ] ℝ) (d : ℝ) : Hom where
  toFun p := join (A (head3 p) + p 3 • b) (ℓ (head3 p) + p 3 * d)
  map_add' := by
    intro p q
    have h : head3 (p + q) = head3 p + head3 q := rfl
    simp only [h, map_add, Pi.add_apply, add_smul, add_mul]
    rw [add_add_add_comm (A (head3 p)), add_add_add_comm (ℓ (head3 p)), join_add]
  map_smul' := by
    intro c p
    have h : head3 (c • p) = c • head3 p := rfl
    simp only [h, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [mul_smul, ← smul_add, mul_assoc, ← mul_add, join_smul]

private theorem block_lift (A : X →ₗ[ℝ] X) (b : X) (ℓ : X →ₗ[ℝ] ℝ) (d : ℝ) (x : X) :
    block A b ℓ d (lift x) = join (A x + b) (ℓ x + d) := by
  change join (A (head3 (lift x)) + lift x 3 • b)
    (ℓ (head3 (lift x)) + lift x 3 * d) = _
  rw [head_lift, lift_last, one_smul, one_mul]

theorem denominator_block (A : X →ₗ[ℝ] X) (b : X) (ℓ : X →ₗ[ℝ] ℝ) (d : ℝ) (x : X) :
    D (block A b ℓ d) x = ℓ x + d := by
  change block A b ℓ d (lift x) 3 = _
  rw [block_lift, join_last]

theorem image_block (A : X →ₗ[ℝ] X) (b : X) (ℓ : X →ₗ[ℝ] ℝ) (d : ℝ) (x : X) :
    F (block A b ℓ d) x = (ℓ x + d)⁻¹ • (A x + b) := by
  funext i
  change block A b ℓ d (lift x) i.castSucc / block A b ℓ d (lift x) 3 =
    (ℓ x + d)⁻¹ * (A x + b) i
  rw [block_lift, join_coord, join_last, div_eq_mul_inv, mul_comm]

/- Barycentric coordinates of two points. -/

private theorem lift_mix (x y : X) {a b : ℝ} (hab : a + b = 1) :
    lift (a • x + b • y) = a • lift x + b • lift y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change lift _ 3 = a * lift x 3 + b * lift y 3
    rw [lift_last, lift_last, lift_last, mul_one, mul_one, hab]
  · simp only [lift_coord, Pi.add_apply, Pi.smul_apply]

theorem denominator_mix (M : Hom) (x y : X) {a b : ℝ} (hab : a + b = 1) :
    D M (a • x + b • y) = a * D M x + b * D M y := by
  unfold D RealWeights.denominator
  rw [lift_mix x y hab, map_add, map_smul, map_smul]
  rfl

theorem image_mix {M : Hom} {x y : X} (hx : 0 < D M x) (hy : 0 < D M y)
    {a b : ℝ} (hab : a + b = 1) :
    F M (a • x + b • y) =
      (a * D M x / (a * D M x + b * D M y)) • F M x +
      (b * D M y / (a * D M x + b * D M y)) • F M y := by
  have hw : M (lift (a • x + b • y)) =
      (a * D M x) • lift (F M x) + (b * D M y) • lift (F M y) := by
    rw [lift_mix _ _ hab, map_add, map_smul, map_smul,
      RealWeights.vertex_image M hx (rfl : F M x = F M x),
      RealWeights.vertex_image M hy (rfl : F M y = F M y), smul_smul, smul_smul]
  funext i
  change M (lift (a • x + b • y)) i.castSucc / D M (a • x + b • y) = _
  rw [hw, denominator_mix M x y hab]
  simp only [Pi.add_apply, Pi.smul_apply, lift_coord, smul_eq_mul]
  rw [add_div, div_mul_eq_mul_div, div_mul_eq_mul_div]

private theorem pullback_coefficients {p q a b : ℝ}
    (hp : 0 < p) (hq : 0 < q) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ c + d = 1 ∧ c * p / (c * p + d * q) = a ∧
      d * q / (c * p + d * q) = b := by
  let r := a / p + b / q
  have hr : 0 < r := add_pos (div_pos ha hp) (div_pos hb hq)
  have he : a / p / r * p = a / r := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hp.ne']
  have hf : b / q / r * q = b / r := by rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hq.ne']
  have hg : a / r + b / r = 1 / r := by rw [← add_div, hab]
  refine ⟨a / p / r, b / q / r, div_pos (div_pos ha hp) hr, div_pos (div_pos hb hq) hr,
    ?_, ?_, ?_⟩
  · rw [← add_div]
    exact div_self hr.ne'
  · rw [he, hf, hg, div_div_div_cancel_right₀ hr.ne', div_one]
  · rw [he, hf, hg, div_div_div_cancel_right₀ hr.ne', div_one]

variable {M N : Hom} {s t u : Set X}

/-- Both inclusions, including the case of coincident image endpoints. -/
theorem image_openSegment {x y : X} (hx : 0 < D M x) (hy : 0 < D M y) :
    F M '' openSegment ℝ x y = openSegment ℝ (F M x) (F M y) := by
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨a,b,ha,hb,hab,rfl⟩, rfl⟩
    have hp := mul_pos ha hx
    have hq := mul_pos hb hy
    have hr := add_pos hp hq
    exact ⟨_, _, div_pos hp hr, div_pos hq hr, by rw [← add_div, div_self hr.ne'],
      (image_mix hx hy hab).symm⟩
  · rintro _ ⟨a,b,ha,hb,hab,rfl⟩
    obtain ⟨c,d,hc,hd,hcd,h₁,h₂⟩ := pullback_coefficients hx hy ha hb hab
    exact ⟨_, ⟨c,d,hc,hd,hcd,rfl⟩, by rw [image_mix hx hy hcd, h₁, h₂]⟩

theorem image_segment {x y : X} (hx : 0 < D M x) (hy : 0 < D M y) :
    F M '' segment ℝ x y = segment ℝ (F M x) (F M y) := by
  rw [← insert_endpoints_openSegment, image_insert_eq, image_insert_eq,
    image_openSegment hx hy, insert_endpoints_openSegment]

theorem positive_region_convex (M : Hom) : Convex ℝ {x | 0 < D M x} := by
  refine convex_iff_openSegment_subset.mpr ?_
  rintro x hx y hy _ ⟨a,b,ha,hb,hab,rfl⟩
  change 0 < D M (a • x + b • y)
  rw [denominator_mix _ _ _ hab]
  exact add_pos (mul_pos ha hx) (mul_pos hb hy)

/-- Positivity at generators suffices, including lower-dimensional parents. -/
theorem positive_convexHull (hp : PositiveOn M s) : PositiveOn M (convexHull ℝ s) :=
  convexHull_min (show s ⊆ {x | 0 < D M x} from hp) (positive_region_convex M)

theorem image_convex (hp : PositiveOn M s) (hs : Convex ℝ s) :
    Convex ℝ (F M '' s) := by
  refine convex_iff_segment_subset.mpr ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [← image_segment (hp hx) (hp hy)]
  exact image_mono (hs.segment_subset hx hy)

/-- Restricting the inverse image to the positive chart is essential here. -/
theorem preimage_convex (M : Hom) (ht : Convex ℝ t) :
    Convex ℝ ({x | 0 < D M x} ∩ (F M ⁻¹' t)) := by
  refine convex_iff_segment_subset.mpr ?_
  intro x hx y hy z hz
  refine ⟨(positive_region_convex M).segment_subset hx.1 hy.1 hz, ?_⟩
  apply ht.segment_subset (show F M x ∈ t from hx.2) (show F M y ∈ t from hy.2)
  rw [← image_segment (show 0 < D M x from hx.1) (show 0 < D M y from hy.1)]
  exact ⟨z,hz,rfl⟩

/-- The generator set may be infinite, and no injectivity is required. -/
theorem image_convexHull (hp : PositiveOn M s) :
    F M '' convexHull ℝ s = convexHull ℝ (F M '' s) := by
  apply Subset.antisymm
  · have h : s ⊆ {x | 0 < D M x} ∩ (F M ⁻¹' convexHull ℝ (F M '' s)) := by
      intro x hx
      exact ⟨hp hx, subset_convexHull ℝ _ ⟨x,hx,rfl⟩⟩
    have hh := convexHull_min h (preimage_convex M (convex_convexHull ℝ _))
    exact image_subset_iff.mpr (fun _ hx => (hh hx).2)
  · exact convexHull_min (image_mono (subset_convexHull ℝ s))
      (image_convex (positive_convexHull hp) (convex_convexHull ℝ s))

/- Injectivity and inverse charts. -/

theorem injOn_of_homogeneous (hm : Function.Injective M) (hp : PositiveOn M s) :
    InjOn (F M) s := by
  intro x hx y hy hxy
  have h : (D M x)⁻¹ • lift x = (D M y)⁻¹ • lift y := by
    apply hm
    rw [map_smul, map_smul]
    exact (lift_of_projection _ (hp hx)).symm.trans
      ((congrArg lift hxy).trans (lift_of_projection _ (hp hy)))
  have hd : (D M x)⁻¹ = (D M y)⁻¹ := by
    have hlast := congrFun h 3
    simpa only [Pi.smul_apply, lift_last, smul_eq_mul, mul_one] using hlast
  rw [hd] at h
  have he := smul_right_injective H (inv_ne_zero (hp hy).ne') h
  funext i
  simpa only [lift_coord] using congrFun he i.castSucc

/-- The inverse chart has reciprocal denominator on the entire projected cell. -/
theorem inverse_chart (hinv : Function.LeftInverse N M) {x : X} (hx : 0 < D M x) :
    D N (F M x) = (D M x)⁻¹ ∧ F N (F M x) = x := by
  have hid : N (lift (F M x)) = (D M x)⁻¹ • lift x := by
    change N (lift (project (M (lift x)))) = _
    rw [lift_of_projection _ hx, map_smul, hinv]
    rfl
  have hd : D N (F M x) = (D M x)⁻¹ := by
    change N (lift (F M x)) 3 = _
    rw [hid, Pi.smul_apply, lift_last, smul_eq_mul, mul_one]
  refine ⟨hd, ?_⟩
  funext i
  change N (lift (F M x)) i.castSucc / D N (F M x) = _
  rw [hid, hd, Pi.smul_apply, lift_coord, smul_eq_mul, mul_div_cancel_left₀ _ (inv_ne_zero hx.ne')]

theorem inverse_positive (hinv : Function.LeftInverse N M) (hp : PositiveOn M s) :
    PositiveOn N (F M '' s) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [(inverse_chart hinv (hp hx)).1]
  exact inv_pos.mpr (hp hx)

theorem image_inter (hi : InjOn (F M) s) (ht : t ⊆ s) (hu : u ⊆ s) :
    F M '' (t ∩ u) = F M '' t ∩ F M '' u := hi.image_inter ht hu

/- Faces, vertices and contacts. -/

theorem image_convex_iff (hp : PositiveOn M s) (hi : InjOn (F M) s)
    (hs : Convex ℝ s) (ht : t ⊆ s) :
    Convex ℝ (F M '' t) ↔ Convex ℝ t := by
  refine ⟨fun hc => convex_iff_segment_subset.mpr ?_,
    image_convex (fun _ hx => hp (ht hx))⟩
  intro x hx y hy z hz
  apply (hi.mem_image_iff ht (hs.segment_subset (ht hx) (ht hy) hz)).mp
  apply hc.segment_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
  rw [← image_segment (hp (ht hx)) (hp (ht hy))]
  exact ⟨z,hz,rfl⟩

theorem image_isExtreme_iff (hp : PositiveOn M s) (hi : InjOn (F M) s)
    (hs : Convex ℝ s) (ht : t ⊆ s) :
    IsExtreme ℝ (F M '' s) (F M '' t) ↔ IsExtreme ℝ s t := by
  constructor
  · intro he
    refine ⟨ht, ?_⟩
    intro x hx y hy z hz hseg
    have him : F M z ∈ openSegment ℝ (F M x) (F M y) := by
      rw [← image_openSegment (hp hx) (hp hy)]
      exact ⟨z,hseg,rfl⟩
    obtain ⟨ha,hb⟩ := he.2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      (mem_image_of_mem _ hz) him
    exact ⟨(hi.mem_image_iff ht hx).mp ha, (hi.mem_image_iff ht hy).mp hb⟩
  · intro he
    refine ⟨image_mono ht, ?_⟩
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ hseg
    rw [← image_openSegment (hp hx) (hp hy)] at hseg
    obtain ⟨w,hw,heq⟩ := hseg
    have hwz : w = z := hi (hs.segment_subset hx hy (openSegment_subset_segment ℝ x y hw))
      (ht hz) heq
    subst w
    obtain ⟨ha,hb⟩ := he.2 hx hy hz hw
    exact ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb⟩

theorem image_extremePoints (hp : PositiveOn M s) (hi : InjOn (F M) s) (hs : Convex ℝ s) :
    F M '' s.extremePoints ℝ = (F M '' s).extremePoints ℝ := by
  have h (x : X) (hx : x ∈ s) :
      F M x ∈ (F M '' s).extremePoints ℝ ↔ x ∈ s.extremePoints ℝ := by
    rw [← isExtreme_singleton, ← isExtreme_singleton, ← image_singleton]
    exact image_isExtreme_iff hp hi hs (singleton_subset_iff.mpr hx)
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact (h x hx.1).mpr hx
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hy.1
    exact ⟨x,(h x hx).mp hy,rfl⟩

/-- Every convex extreme face in the image has a unique convex extreme preimage. -/
theorem face_preimage (hp : PositiveOn M s) (hi : InjOn (F M) s) (hs : Convex ℝ s)
    (ht : Convex ℝ t) (he : IsExtreme ℝ (F M '' s) t) :
    ∃! u : Set X, Convex ℝ u ∧ IsExtreme ℝ s u ∧ F M '' u = t := by
  let v := s ∩ F M ⁻¹' t
  have hv : v ⊆ s := inter_subset_left
  have hve : F M '' v = t :=
    (image_inter_preimage _ _ _).trans (inter_eq_self_of_subset_right he.1)
  refine ⟨v, ⟨(image_convex_iff hp hi hs hv).mp (hve.symm ▸ ht),
    (image_isExtreme_iff hp hi hs hv).mp (hve.symm ▸ he), hve⟩, ?_⟩
  rintro u ⟨_,hu,huv⟩
  exact (hi.image_eq_image_iff hu.1 hv).mp (huv.trans hve.symm)

/-- A plane equation represented by a homogeneous linear form keeps its zero
    set and the signs on both sides after composing the form with the inverse. -/
theorem plane_sign (hinv : Function.LeftInverse N M) (L : H →ₗ[ℝ] ℝ)
    {x : X} (hx : 0 < D M x) :
    let y := (L.comp N) (lift (F M x))
    let z := L (lift x)
    (y = 0 ↔ z = 0) ∧ (0 < y ↔ 0 < z) ∧ (y < 0 ↔ z < 0) := by
  have h : (L.comp N) (lift (F M x)) = (D M x)⁻¹ * L (lift x) := by
    change L (N (lift (project (M (lift x))))) = _
    rw [lift_of_projection _ hx, map_smul, hinv, map_smul]
    rfl
  have hd := inv_pos.mpr hx
  dsimp only
  rw [h]
  refine ⟨by simp only [mul_eq_zero, hd.ne', false_or], mul_pos_iff_of_pos_left hd, ?_⟩
  simpa only [mul_zero] using
    (mul_lt_mul_left hd : (D M x)⁻¹ * L (lift x) < (D M x)⁻¹ * 0 ↔ L (lift x) < 0)

/-- Transport an arbitrary indexed cover by convex cells meeting along common
    extreme subsets. Both the incidence relation and the exact intersections
    are tracked. The union need not itself be convex. -/
theorem transport_complex {ι : Type*} (c : ι → Set X) (hp : PositiveOn M s)
    (hi : InjOn (F M) s) (cover : (⋃ i, c i) = s) (hc : ∀ i, Convex ℝ (c i))
    (meet : ∀ i j, IsExtreme ℝ (c i) (c i ∩ c j)) :
    (⋃ i, F M '' c i) = F M '' s ∧
    (∀ i, Convex ℝ (F M '' c i)) ∧
    ∀ i j, F M '' (c i ∩ c j) = F M '' c i ∩ F M '' c j ∧
      IsExtreme ℝ (F M '' c i) (F M '' c i ∩ F M '' c j) := by
  have sub (i) : c i ⊆ s := cover ▸ subset_iUnion c i
  have pos (i) : PositiveOn M (c i) := fun _ hx => hp (sub i hx)
  refine ⟨by rw [← image_iUnion, cover], fun i => image_convex (pos i) (hc i), ?_⟩
  intro i j
  have eq := image_inter hi (sub i) (sub j)
  refine ⟨eq, ?_⟩
  rw [← eq]
  exact (image_isExtreme_iff (pos i) (hi.mono (sub i)) (hc i) inter_subset_left).mpr
    (meet i j)

/-- For a hull complex, only the denominators at its specified generators must
    be checked. This applies to any finite family of finitely generated cells. -/
theorem transport_hulls {ι : Type*} (v : ι → Set X) (hm : Function.Injective M)
    (hv : ∀ i, PositiveOn M (v i)) (cover : (⋃ i, convexHull ℝ (v i)) = s)
    (meet : ∀ i j, IsExtreme ℝ (convexHull ℝ (v i))
      (convexHull ℝ (v i) ∩ convexHull ℝ (v j))) :
    let c := fun i => convexHull ℝ (F M '' v i)
    (⋃ i, c i) = F M '' s ∧
    ∀ i j, F M '' (convexHull ℝ (v i) ∩ convexHull ℝ (v j)) = c i ∩ c j ∧
      IsExtreme ℝ (c i) (c i ∩ c j) := by
  have hp : PositiveOn M s := by
    intro x hx
    rw [← cover] at hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact positive_convexHull (hv i) hi
  have h := transport_complex (fun i => convexHull ℝ (v i)) hp
    (injOn_of_homogeneous hm hp) cover (fun _ => convex_convexHull ℝ _) meet
  have he (i : ι) : convexHull ℝ (F M '' v i) = F M '' convexHull ℝ (v i) :=
    (image_convexHull (hv i)).symm
  dsimp only
  simp_rw [he]
  exact ⟨h.1,h.2.2⟩

private theorem lift_continuous : Continuous lift := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Continuous (fun x : X => lift x 3)
    simp only [lift_last]
    exact continuous_const
  · simp only [lift_coord]
    exact continuous_apply j

theorem continuousOn_F (hp : PositiveOn M s) : ContinuousOn (F M) s := by
  have h (j : Fin 4) : Continuous (fun x : X => M (lift x) j) :=
    (continuous_apply j).comp (M.continuous_on_pi.comp lift_continuous)
  apply continuousOn_pi.mpr
  intro i
  exact (h i.castSucc).continuousOn.div (h 3).continuousOn (fun _ hx => (hp hx).ne')

#print axioms denominator_block
#print axioms image_block
#print axioms denominator_mix
#print axioms image_mix
#print axioms image_openSegment
#print axioms image_segment
#print axioms positive_region_convex
#print axioms positive_convexHull
#print axioms image_convex
#print axioms preimage_convex
#print axioms image_convexHull
#print axioms injOn_of_homogeneous
#print axioms inverse_chart
#print axioms inverse_positive
#print axioms image_inter
#print axioms image_convex_iff
#print axioms image_isExtreme_iff
#print axioms image_extremePoints
#print axioms face_preimage
#print axioms plane_sign
#print axioms transport_complex
#print axioms transport_hulls
#print axioms continuousOn_F

end
end PolyHex.Projection
