import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
  Reflection filling, Section 6. Coordinates are horizontal position and height.
  The upper polytope is specified by finitely many actual support inequalities.
  The maximum of their normalized values determines the ray parameter and
  attains a support plane. Only an upper bound on the heights is needed.
-/

namespace PolyHex.Reflection
noncomputable section
open Set

abbrev Plane := Fin 2 → ℝ
abbrev Point := Plane × ℝ

structure Supports (ι : Type*) where
  η : ℝ
  n : ι → Plane →ₗ[ℝ] ℝ
  a : ι → ℝ
  c : ι → ℝ
  pos : 0 < η
  up : ∀ i, 0 ≤ a i
  inside : ∀ i, η * a i < c i

variable {ι : Type*} [Fintype ι] [Nonempty ι] (P : Supports ι)

def upper : Set Point :=
  {v | 0 ≤ v.2 ∧ ∀ i, P.n i v.1 + P.a i * v.2 ≤ P.c i}

def surface : Set Point :=
  {v | v ∈ upper P ∧ ∃ i, P.n i v.1 + P.a i * v.2 = P.c i}

def section0 : Set Plane := {x | ∀ i, P.n i x ≤ P.c i}

def HeightBound : Prop := ∃ R : ℝ, 0 < R ∧ ∀ v ∈ upper P, v.2 ≤ R

/-- With centers at heights d and e, the output displacement from the second
    center is k times the input displacement from the first center. -/
def ray (d e k : ℝ) (v : Point) : Point := (k • v.1, e + k * (v.2 - d))

def ratio (d e : ℝ) (z : Point) (i : ι) : ℝ :=
  (P.n i z.1 + P.a i * (z.2 - e)) / (P.c i - P.a i * d)

def gauge (d e : ℝ) (z : Point) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (ratio P d e z)

omit [Fintype ι] [Nonempty ι] in
private theorem denominator {d : ℝ} (hd : d ≤ P.η) (i : ι) :
    0 < P.c i - P.a i * d := by
  apply sub_pos.mpr
  exact (mul_le_mul_of_nonneg_left hd (P.up i)).trans_lt
    ((mul_comm _ _).trans_lt (P.inside i))

private theorem le_gauge (d e : ℝ) (z : Point) (i : ι) :
    ratio P d e z i ≤ gauge P d e z :=
  Finset.le_sup' _ (Finset.mem_univ i)

private theorem attained (d e : ℝ) (z : Point) :
    ∃ i, gauge P d e z = ratio P d e z i := by
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (ratio P d e z)
  exact ⟨i,h⟩

theorem gauge_le {d : ℝ} (hd : d ≤ P.η) (e : ℝ) (z : Point) (t : ℝ) :
    gauge P d e z ≤ t ↔
      ∀ i, P.n i z.1 + P.a i * (z.2 - e + t * d) ≤ t * P.c i := by
  unfold gauge
  rw [Finset.sup'_le_iff]
  constructor
  · intro h i
    have hi := (div_le_iff₀ (denominator P hd i)).mp (h i (Finset.mem_univ _))
    linarith only [hi]
  · intro h i _
    apply (div_le_iff₀ (denominator P hd i)).mpr
    linarith only [h i]

/-- The equality case includes an actual tight support inequality. -/
theorem ray_surface_iff {d : ℝ} (hd : d ≤ P.η) (e : ℝ) {k : ℝ} (hk : 0 < k)
    (v : Point) (hy : 0 ≤ v.2) :
    v ∈ surface P ↔ gauge P d e (ray d e k v) = k := by
  have bound (i : ι) : ratio P d e (ray d e k v) i ≤ k ↔
      P.n i v.1 + P.a i * v.2 ≤ P.c i := by
    rw [ratio, div_le_iff₀ (denominator P hd i)]
    simp only [ray, map_smul, smul_eq_mul]
    constructor
    · intro h
      apply (mul_le_mul_left hk).mp
      linarith only [h]
    · intro h
      linarith only [mul_le_mul_of_nonneg_left h hk.le]
  have tight (i : ι) : ratio P d e (ray d e k v) i = k ↔
      P.n i v.1 + P.a i * v.2 = P.c i := by
    rw [ratio, div_eq_iff (denominator P hd i).ne']
    simp only [ray, map_smul, smul_eq_mul]
    constructor
    · intro h
      apply mul_left_cancel₀ hk.ne'
      linarith only [h]
    · intro h
      linarith only [congrArg (fun t => k * t) h]
  constructor
  · rintro ⟨hu,i,hi⟩
    apply le_antisymm
    · obtain ⟨j,hj⟩ := attained P d e (ray d e k v)
      exact hj.trans_le ((bound j).mpr (hu.2 j))
    · exact ((tight i).mpr hi).symm.trans_le (le_gauge P _ _ _ _)
  · intro h
    obtain ⟨i,hi⟩ := attained P d e (ray d e k v)
    exact ⟨⟨hy,fun j => (bound j).mp ((le_gauge P _ _ _ j).trans_eq h)⟩,
      i,(tight i).mp (hi.symm.trans h)⟩

theorem ray_recover {d e k : ℝ} (hd : d ≤ P.η) {z : Point}
    (he : gauge P d e z = k) (hk : 0 < k) (hy : 0 ≤ z.2 - e + k*d) :
    ∃ v ∈ surface P, ray d e k v = z := by
  let v : Point := (k⁻¹ • z.1, (z.2 - e) / k + d)
  have hv : 0 ≤ v.2 := by
    change 0 ≤ (z.2 - e) / k + d
    rw [← neg_le_iff_add_nonneg, le_div_iff₀ hk]
    linarith only [hy]
  have h : ray d e k v = z := by
    apply Prod.ext
    · exact smul_inv_smul₀ hk.ne' _
    · change e + k * ((z.2 - e) / k + d - d) = z.2
      rw [add_sub_cancel_right, mul_div_cancel₀ _ hk.ne', add_sub_cancel]
  exact ⟨v, (ray_surface_iff P hd e hk v hv).mpr (h.symm ▸ he), h⟩

theorem ray_unique {d e k l : ℝ} (hd : d ≤ P.η) {v w : Point}
    (hv : v ∈ surface P) (hw : w ∈ surface P) (hk : 0 < k) (hl : 0 < l)
    (h : ray d e k v = ray d e l w) : k = l ∧ v = w := by
  have hk' := (ray_surface_iff P hd e hk v hv.1.1).mp hv
  have hl' := (ray_surface_iff P hd e hl w hw.1.1).mp hw
  rw [h, hl'] at hk'
  subst l
  refine ⟨rfl,Prod.ext (smul_right_injective Plane hk.ne' (congrArg Prod.fst h)) ?_⟩
  have h₂ : e + k * (v.2 - d) = e + k * (w.2 - d) := congrArg Prod.snd h
  exact sub_left_inj.mp (mul_left_cancel₀ hk.ne' (add_left_cancel h₂))

def ga := gauge P P.η P.η
def gb := gauge P (-3 * P.η) (-P.η)
def gs (x : Plane) := gauge P 0 0 (x,0)
def outer (y : ℝ) := 1 - y / P.η
def inner (y : ℝ) := (1 + y / P.η) / 3

def q (v : Point) := ray P.η P.η (1/2) v
def k₀ (v : Point) := P.η / (3 * P.η + v.2)
def r (v : Point) : Plane := k₀ P v • v.1

omit [Fintype ι] [Nonempty ι] in
private theorem below : -3 * P.η ≤ P.η := by linarith only [P.pos]

omit [Fintype ι] [Nonempty ι] in
theorem q_eq (v : Point) : q P v = ((1/2 : ℝ) • v.1, (v.2 + P.η) / 2) ∧
    q P v = ray (-3 * P.η) (-P.η) (1/2) v := by
  constructor <;> apply Prod.ext <;> first | rfl | (simp only [q, ray]; ring)

omit [Fintype ι] [Nonempty ι] in
private theorem k₀_range {v : Point} (hv : 0 ≤ v.2) : 0 < k₀ P v ∧ k₀ P v ≤ 1/3 := by
  have h : 0 < 3 * P.η + v.2 := by linarith only [P.pos,hv]
  refine ⟨div_pos P.pos h, (div_le_iff₀ h).mpr ?_⟩
  linarith only [hv]

omit [Fintype ι] [Nonempty ι] in
theorem r_eq {v : Point} (hv : 0 ≤ v.2) :
    ray (-3 * P.η) (-P.η) (k₀ P v) v = (r P v, 0) := by
  refine Prod.ext rfl ?_
  change -P.η + (P.η / (3 * P.η + v.2)) * (v.2 - -3 * P.η) = 0
  rw [show v.2 - -3 * P.η = 3 * P.η + v.2 by ring,
    div_mul_cancel₀ _ (by linarith only [P.pos,hv]), neg_add_cancel]

theorem gb_positive (hb : HeightBound P) {z : Point} (hz : 0 ≤ z.2) : 0 < gb P z := by
  by_contra! h
  have hdir := (gauge_le P (below P) (-P.η) z 0).mp h
  obtain ⟨R,hR,hbound⟩ := hb
  have hp : 0 < z.2 + P.η := add_pos_of_nonneg_of_pos hz P.pos
  let t := (R+1)/(z.2 + P.η)
  have ht : 0 < t := div_pos (by linarith only [hR]) hp
  have he : t * (z.2 + P.η) = R+1 := div_mul_cancel₀ _ hp.ne'
  have hu : (t • z.1, R+1) ∈ upper P := by
    refine ⟨by change 0 ≤ R+1; linarith only [hR], ?_⟩
    intro i
    change P.n i (t • z.1) + P.a i * (R+1) ≤ P.c i
    rw [map_smul, smul_eq_mul, ← he]
    have hc : 0 < P.c i := (mul_nonneg P.pos.le (P.up i)).trans_lt (P.inside i)
    linarith only [hc, mul_le_mul_of_nonneg_left (hdir i) ht.le]
  have hR' : R+1 ≤ R := hbound _ hu
  linarith only [hR']

theorem gs_le (x : Plane) (t : ℝ) :
    gs P x ≤ t ↔ ∀ i, P.n i x ≤ t * P.c i := by
  simpa only [gs, sub_zero, mul_zero, add_zero] using gauge_le P P.pos.le 0 (x,0) t

theorem section_scaled {x : Plane} {t : ℝ} (ht : 0 < t) :
    gs P x ≤ t ↔ ∃ v ∈ section0 P, t • v = x := by
  rw [gs_le]
  constructor
  · intro h
    refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ ht.ne' _⟩
    intro i
    rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ht]
    exact h i
  · rintro ⟨v,hv,rfl⟩ i
    rw [map_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hv i) ht.le

private theorem upper_iff (z : Point) : z ∈ upper P ↔ 0 ≤ z.2 ∧ ga P z ≤ 1 := by
  rw [ga, gauge_le P le_rfl]
  simp only [upper, mem_setOf_eq, one_mul, sub_add_cancel]

private theorem half_iff (z : Point) : ga P z ≤ 1/2 ↔ gb P z ≤ 1/2 := by
  rw [ga, gb, gauge_le P le_rfl, gauge_le P (below P)]
  rw [show z.2 - P.η + 1/2 * P.η = z.2 - -P.η + 1/2 * (-3 * P.η) by ring]

private theorem outer_iff (z : Point) : ga P z ≤ outer P z.2 ↔ gs P z.1 ≤ outer P z.2 := by
  rw [ga, gauge_le P le_rfl, gs_le]
  have h : z.2 - P.η + outer P z.2 * P.η = 0 := by
    rw [outer, sub_mul, div_mul_cancel₀ _ P.pos.ne']
    ring
  simp only [h, mul_zero, add_zero]

private theorem inner_iff (z : Point) : gb P z ≤ inner P z.2 ↔ gs P z.1 ≤ inner P z.2 := by
  rw [gb, gauge_le P (below P), gs_le]
  have h : z.2 - -P.η + inner P z.2 * (-3 * P.η) = 0 := by
    unfold inner
    field_simp [P.pos.ne']
    ring
  simp only [h, mul_zero, add_zero]

def sweep (d e : ℝ) (I : Point → Set ℝ) (s : Set Point) : Set Point :=
  {z | ∃ v ∈ s, ∃ k ∈ I v, ray d e k v = z}

def layerA (s : Set Point) := sweep P.η P.η (fun _ => Icc (1/2) 1) s
def layerB (s : Set Point) := sweep (-3 * P.η) (-P.η) (fun v => Icc (k₀ P v) (1/2)) s

omit [Fintype ι] [Nonempty ι] in
private theorem outer_le (y k : ℝ) : outer P y ≤ k ↔ 0 ≤ y - P.η + k*P.η := by
  rw [outer, sub_le_comm, le_div_iff₀ P.pos]
  constructor <;> intro h <;> linarith only [h]

omit [Fintype ι] [Nonempty ι] in
private theorem le_inner (y k : ℝ) : k ≤ inner P y ↔ 0 ≤ y - -P.η + k*(-3*P.η) := by
  rw [inner, le_div_iff₀ (by norm_num : (0:ℝ) < 3), ← sub_le_iff_le_add',
    le_div_iff₀ P.pos]
  constructor <;> intro h <;> linarith only [h]

omit [Fintype ι] [Nonempty ι] in
private theorem ray_above {v : Point} (hv : 0 ≤ v.2) (k : ℝ) :
    k₀ P v ≤ k ↔ 0 ≤ (ray (-3*P.η) (-P.η) k v).2 := by
  rw [k₀, div_le_iff₀ (show 0 < 3*P.η + v.2 by linarith only [P.pos,hv])]
  simp only [ray]
  constructor <;> intro h <;> linarith only [h]

theorem mem_layerA (z : Point) : z ∈ layerA P (surface P) ↔
    1/2 ≤ ga P z ∧ ga P z ≤ 1 ∧ outer P z.2 ≤ ga P z := by
  constructor
  · rintro ⟨v,hv,k,hk,rfl⟩
    have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk.1
    rw [ga, (ray_surface_iff P le_rfl P.η hp v hv.1.1).mp hv, outer_le]
    refine ⟨hk.1,hk.2,?_⟩
    simp only [ray]
    linarith only [mul_nonneg hp.le hv.1.1]
  · rintro ⟨h₁,h₂,h₃⟩
    obtain ⟨v,hv,he⟩ := ray_recover P (d := P.η) (e := P.η) (z := z) le_rfl rfl
      (lt_of_lt_of_le (by norm_num) h₁) ((outer_le P _ _).mp h₃)
    exact ⟨v,hv,_,⟨h₁,h₂⟩,he⟩

theorem mem_layerB (hb : HeightBound P) (z : Point) : z ∈ layerB P (surface P) ↔
    0 ≤ z.2 ∧ gb P z ≤ 1/2 ∧ gb P z ≤ inner P z.2 := by
  constructor
  · rintro ⟨v,hv,k,hk,rfl⟩
    have hp := (k₀_range P hv.1.1).1.trans_le hk.1
    rw [gb, (ray_surface_iff P (below P) (-P.η) hp v hv.1.1).mp hv, le_inner]
    refine ⟨(ray_above P hv.1.1 k).mp hk.1,hk.2,?_⟩
    simp only [ray]
    linarith only [mul_nonneg hp.le hv.1.1]
  · rintro ⟨hy,h₂,h₃⟩
    obtain ⟨v,hv,he⟩ := ray_recover P (e := -P.η) (z := z) (below P) rfl
      (gb_positive P hb hy) ((le_inner P _ _).mp h₃)
    exact ⟨v,hv,_,⟨(ray_above P hv.1.1 _).mpr (by rw [gb, he]; exact hy),h₂⟩,he⟩

theorem r_injective : InjOn (r P) (surface P) := by
  intro v hv w hw he
  have h := r_eq P hv.1.1
  rw [he, ← r_eq P hw.1.1] at h
  exact (ray_unique P (below P) hv hw (k₀_range P hv.1.1).1 (k₀_range P hw.1.1).1 h).2

omit [Fintype ι] [Nonempty ι] in
theorem mirror_iff (z : Plane) : (z,0) ∈ layerB P (surface P) ↔ z ∈ r P '' surface P := by
  constructor
  · rintro ⟨v,hv,k,_,he⟩
    have h : -P.η + k * (v.2 - -3 * P.η) = 0 := congrArg Prod.snd he
    have hk : k₀ P v = k := by
      rw [k₀, div_eq_iff (by linarith only [P.pos,hv.1.1])]
      linarith only [h]
    rw [← hk, r_eq P hv.1.1] at he
    exact ⟨v,hv,congrArg Prod.fst he⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨v,hv,_,⟨le_rfl,(k₀_range P hv.1.1).2.trans (by norm_num)⟩,r_eq P hv.1.1⟩

theorem r_image (hb : HeightBound P) :
    r P '' surface P = (fun x : Plane => (1/3 : ℝ) • x) '' section0 P := by
  ext x
  rw [← mirror_iff, mem_layerB P hb]
  have h := inner_iff P (x,0)
  have hh : inner P 0 = 1/3 := by simp [inner]
  change gb P (x,0) ≤ inner P 0 ↔ gs P x ≤ inner P 0 at h
  rw [hh] at h
  change 0 ≤ (0:ℝ) ∧ gb P (x,0) ≤ 1/2 ∧ gb P (x,0) ≤ inner P 0 ↔
    ∃ v ∈ section0 P, (1/3:ℝ) • v = x
  rw [hh, ← section_scaled P (by norm_num : (0:ℝ) < 1/3), ← h]
  exact ⟨fun t => t.2.2, fun t => ⟨le_rfl,t.trans (by norm_num),t⟩⟩

/-- Horizontal sections of the outer and inner truncated cones. -/
def outerCone : Set Point :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ P.η/2 ∧ gs P z.1 ≤ outer P z.2}

def innerCone : Set Point :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ P.η/2 ∧ gs P z.1 ≤ inner P z.2}

def belt : Set Point :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ P.η/2 ∧ inner P z.2 ≤ gs P z.1 ∧ gs P z.1 ≤ outer P z.2}

omit [Fintype ι] [Nonempty ι] in
theorem scales {y : ℝ} (hy : 0 ≤ y) (ht : y ≤ P.η/2) :
    1/3 ≤ inner P y ∧ inner P y ≤ 1/2 ∧ 1/2 ≤ outer P y ∧ outer P y ≤ 1 := by
  have h0 := div_nonneg hy P.pos.le
  have h1 : y / P.η ≤ 1/2 := (div_le_iff₀ P.pos).mpr (by linarith only [ht])
  unfold inner outer
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

omit [Fintype ι] [Nonempty ι] in
theorem strict_gap {y : ℝ} (ht : y < P.η/2) : inner P y < outer P y := by
  have h : y / P.η < 1/2 := (div_lt_iff₀ P.pos).mpr (by linarith only [ht])
  unfold inner outer
  linarith only [h]

omit [Fintype ι] [Nonempty ι] in
private theorem top_scales {y : ℝ} (ht : P.η/2 ≤ y) :
    outer P y ≤ 1/2 ∧ 1/2 ≤ inner P y := by
  have h : 1/2 ≤ y / P.η := (le_div_iff₀ P.pos).mpr (by linarith only [ht])
  unfold inner outer
  constructor <;> linarith only [h]

theorem mem_Q (z : Point) : z ∈ q P '' upper P ↔ P.η/2 ≤ z.2 ∧ ga P z ≤ 1/2 := by
  rw [ga, gauge_le P le_rfl]
  constructor
  · rintro ⟨v,hv,rfl⟩
    rw [(q_eq P v).1]
    refine ⟨by simp only; linarith only [hv.1], ?_⟩
    intro i
    simp only [map_smul, smul_eq_mul]
    linarith only [hv.2 i]
  · rintro ⟨hy,h⟩
    refine ⟨((2:ℝ) • z.1, 2*z.2 - P.η), ⟨by simp only; linarith only [hy], ?_⟩, ?_⟩
    · intro i
      simp only [map_smul, smul_eq_mul]
      linarith only [h i]
    · rw [(q_eq P _).1]
      apply Prod.ext
      · simp only [smul_smul, one_div, inv_mul_cancel₀ (two_ne_zero : (2:ℝ) ≠ 0), one_smul]
      · simp only
        ring

theorem first_cover : upper P = layerA P (surface P) ∪ q P '' upper P ∪ outerCone P := by
  ext z
  rw [upper_iff, mem_union, mem_union, mem_layerA, mem_Q]
  constructor
  · rintro ⟨hy,hg⟩
    rcases le_total z.2 (P.η/2) with hlo|hhi
    · rcases le_total (ga P z) (outer P z.2) with ho|ho
      · exact Or.inr ⟨hy,hlo,(outer_iff P z).mp ho⟩
      · exact Or.inl (Or.inl ⟨(scales P hy hlo).2.2.1.trans ho,hg,ho⟩)
    · rcases le_total (ga P z) (1/2) with h|h
      · exact Or.inl (Or.inr ⟨hhi,h⟩)
      · exact Or.inl (Or.inl ⟨h,hg,(top_scales P hhi).1.trans h⟩)
  · rintro ((⟨_,hg,ho⟩|⟨hy,hg⟩)|⟨hy,hlo,hg⟩)
    · have h := (outer_le P _ _).mp ho
      exact ⟨by linarith only [h, mul_le_mul_of_nonneg_right hg P.pos.le], hg⟩
    · exact ⟨by linarith only [P.pos,hy],hg.trans (by norm_num)⟩
    · exact ⟨hy, ((outer_iff P z).mpr hg).trans (scales P hy hlo).2.2.2⟩

theorem second_cover (hb : HeightBound P) :
    layerB P (surface P) = q P '' upper P ∪ innerCone P := by
  ext z
  rw [mem_layerB P hb, mem_union, mem_Q, half_iff]
  constructor
  · rintro ⟨hy,hg,hi⟩
    rcases le_total z.2 (P.η/2) with hlo|hhi
    · exact Or.inr ⟨hy,hlo,(inner_iff P z).mp hi⟩
    · exact Or.inl ⟨hhi,hg⟩
  · rintro (⟨ht,hg⟩|⟨hy,hlo,hi⟩)
    · exact ⟨by linarith only [P.pos,ht],hg,hg.trans (top_scales P ht).2⟩
    · have h := (inner_iff P z).mpr hi
      exact ⟨hy,h.trans (scales P hy hlo).2.1,h⟩

theorem belt_fill : outerCone P = innerCone P ∪ belt P := by
  ext z
  constructor
  · rintro ⟨hy,ht,ho⟩
    rcases le_total (gs P z.1) (inner P z.2) with h|h
    · exact Or.inl ⟨hy,ht,h⟩
    · exact Or.inr ⟨hy,ht,h,ho⟩
  · rintro (⟨hy,ht,hi⟩|⟨hy,ht,_,ho⟩)
    · have h := scales P hy ht
      exact ⟨hy,ht,hi.trans (h.2.1.trans h.2.2.1)⟩
    · exact ⟨hy,ht,ho⟩

theorem coverage (hb : HeightBound P) :
    upper P = layerA P (surface P) ∪ layerB P (surface P) ∪ belt P := by
  rw [second_cover P hb, ← union_assoc, union_assoc _ (innerCone P), ← belt_fill]
  exact first_cover P

/- Exact layer contacts for arbitrary surface patches. -/

theorem sweep_inter {d e : ℝ} (hd : d ≤ P.η) {G H : Set Point}
    (hG : G ⊆ surface P) (hH : H ⊆ surface P) {I : Point → Set ℝ}
    (hI : ∀ v ∈ surface P, ∀ k ∈ I v, 0 < k) :
    sweep d e I G ∩ sweep d e I H = sweep d e I (G ∩ H) := by
  ext z
  constructor
  · rintro ⟨⟨v,hv,k,hk,he⟩,w,hw,l,hl,hf⟩
    have eq := ray_unique P hd (hG hv) (hH hw) (hI v (hG hv) k hk)
      (hI w (hH hw) l hl) (he.trans hf.symm)
    exact ⟨v,⟨hv,eq.2.symm ▸ hw⟩,k,hk,he⟩
  · rintro ⟨v,⟨hv,hw⟩,k,hk,he⟩
    exact ⟨⟨v,hv,k,hk,he⟩,v,hw,k,hk,he⟩

theorem layerA_inter {G H : Set Point} (hG : G ⊆ surface P) (hH : H ⊆ surface P) :
    layerA P G ∩ layerA P H = layerA P (G ∩ H) :=
  sweep_inter P le_rfl hG hH (fun _ _ _ hk => lt_of_lt_of_le (by norm_num) hk.1)

theorem layerB_inter {G H : Set Point} (hG : G ⊆ surface P) (hH : H ⊆ surface P) :
    layerB P G ∩ layerB P H = layerB P (G ∩ H) :=
  sweep_inter P (below P) hG hH (fun _ hv _ hk => (k₀_range P hv.1.1).1.trans_le hk.1)

theorem cross_inter {G H : Set Point} (hG : G ⊆ surface P) (hH : H ⊆ surface P) :
    layerA P G ∩ layerB P H = q P '' (G ∩ H) := by
  ext z
  constructor
  · rintro ⟨⟨v,hv,k,hk,he⟩,w,hw,l,hl,hf⟩
    have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk.1
    have hq := (k₀_range P (hH hw).1.1).1.trans_le hl.1
    have ha : ga P z = k := by
      rw [← he]
      exact (ray_surface_iff P le_rfl _ hp v (hG hv).1.1).mp (hG hv)
    have hb : gb P z = l := by
      rw [← hf]
      exact (ray_surface_iff P (below P) _ hq w (hH hw).1.1).mp (hH hw)
    have hk' : k = 1/2 :=
      le_antisymm (ha.symm.trans_le ((half_iff P z).mpr (hb.trans_le hl.2))) hk.1
    rw [hk'] at he
    change q P v = z at he
    have eq := ray_unique P (below P) (hG hv) (hH hw)
      (by norm_num : (0:ℝ) < 1/2) hq
      ((q_eq P v).2.symm.trans (he.trans hf.symm))
    exact ⟨v,⟨hv,eq.2.symm ▸ hw⟩,he⟩
  · rintro ⟨v,⟨hv,hw⟩,rfl⟩
    exact ⟨⟨v,hv,1/2,⟨le_rfl,by norm_num⟩,rfl⟩,v,hw,1/2,
      ⟨(k₀_range P (hG hv).1.1).2.trans (by norm_num),le_rfl⟩,(q_eq P v).2.symm⟩

/- The positive radial sectors of the belt. -/

def rim : Set Plane := {x | (x,0) ∈ surface P}

def sector (E : Set Plane) : Set Point :=
  {z | 0 ≤ z.2 ∧ z.2 ≤ P.η/2 ∧ ∃ v ∈ E, ∃ t ∈ Icc (inner P z.2) (outer P z.2), t • v = z.1}

theorem radial_iff (x : Plane) {t : ℝ} (ht : 0 < t) :
    gs P x = t ↔ ∃ v ∈ rim P, t • v = x := by
  constructor
  · intro h
    obtain ⟨v,hv,he⟩ := ray_recover P (d := 0) (e := 0) (z := (x,0)) P.pos.le h ht
      (by simp)
    have hy : v.2 = 0 := by
      have hy : 0 + t * (v.2 - 0) = (0 : ℝ) := congrArg Prod.snd he
      rw [zero_add,sub_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left ht.ne'
    exact ⟨v.1,by change (v.1,0) ∈ surface P; rw [← hy]; exact hv, congrArg Prod.fst he⟩
  · rintro ⟨v,hv,rfl⟩
    have h := (ray_surface_iff P P.pos.le 0 ht (v,0) le_rfl).mp hv
    simpa only [ray, sub_zero, mul_zero, add_zero] using h

theorem belt_radial : belt P = sector P (rim P) := by
  ext z
  constructor
  · rintro ⟨hy,ht,hi,ho⟩
    have hp := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (scales P hy ht).1).trans_le hi
    obtain ⟨v,hv,he⟩ := (radial_iff P z.1 hp).mp rfl
    exact ⟨hy,ht,v,hv,_,⟨hi,ho⟩,he⟩
  · rintro ⟨hy,ht,v,hv,t,hi,he⟩
    have hp := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (scales P hy ht).1).trans_le hi.1
    have eq := (radial_iff P z.1 hp).mpr ⟨v,hv,he⟩
    exact ⟨hy,ht,hi.1.trans_eq eq.symm,eq.trans_le hi.2⟩

theorem belt_sectors {κ : Type*} (E : κ → Set Plane) (h : (⋃ i, E i) = rim P) :
    belt P = ⋃ i, sector P (E i) := by
  rw [belt_radial, ← h]
  ext z
  constructor
  · rintro ⟨hy,ht,v,hv,ha⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨i,hy,ht,v,hi,ha⟩
  · intro hz
    obtain ⟨i,hy,ht,v,hv,ha⟩ := mem_iUnion.mp hz
    exact ⟨hy,ht,v,mem_iUnion.mpr ⟨i,hv⟩,ha⟩

theorem sector_inter {E T : Set Plane} (hE : E ⊆ rim P) (hT : T ⊆ rim P) :
    sector P E ∩ sector P T = sector P (E ∩ T) := by
  ext z
  constructor
  · rintro ⟨⟨hy,ht,v,hv,t,hi,he⟩,_,_,w,hw,l,hj,hf⟩
    have h₀ := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (scales P hy ht).1
    have h₁ := h₀.trans_le hi.1
    have h₂ := h₀.trans_le hj.1
    have heq : t = l := ((radial_iff P z.1 h₁).mpr ⟨v,hE hv,he⟩).symm.trans
      ((radial_iff P z.1 h₂).mpr ⟨w,hT hw,hf⟩)
    subst l
    have hvw := smul_right_injective Plane h₁.ne' (he.trans hf.symm)
    exact ⟨hy,ht,v,⟨hv,hvw.symm ▸ hw⟩,t,hi,he⟩
  · rintro ⟨hy,ht,v,⟨hv,hw⟩,ha⟩
    exact ⟨⟨hy,ht,v,hv,ha⟩,hy,ht,v,hw,ha⟩

/-- Lifting a planar rim piece into the mirror. -/
def liftRim (E : Set Plane) : Set Point := {v | v.1 ∈ E ∧ v.2 = 0}

omit [Fintype ι] [Nonempty ι] in
private theorem outer_height {y k : ℝ} :
    outer P y = k ↔ P.η + k * (0 - P.η) = y := by
  have he : y / P.η * P.η = y := div_mul_cancel₀ _ P.pos.ne'
  rw [outer]
  constructor
  · intro h
    linarith only [congrArg (fun r => r * P.η) h,he]
  · intro h
    apply mul_right_cancel₀ P.pos.ne'
    linarith only [h,he]

omit [Fintype ι] [Nonempty ι] in
private theorem inner_height {y k : ℝ} :
    inner P y = k ↔ -P.η + k * (0 - -3 * P.η) = y := by
  have he : y / P.η * P.η = y := div_mul_cancel₀ _ P.pos.ne'
  rw [inner]
  constructor
  · intro h
    linarith only [congrArg (fun r => r * P.η) h,he]
  · intro h
    apply mul_right_cancel₀ P.pos.ne'
    linarith only [h,he]

theorem layerA_sector {G : Set Point} {E : Set Plane} (hG : G ⊆ surface P) (hE : E ⊆ rim P) :
    layerA P G ∩ sector P E = layerA P (G ∩ liftRim E) := by
  ext z
  constructor
  · rintro ⟨⟨v,hv,k,hk,he⟩,hy,ht,u,hu,t,hi,hx⟩
    have hp : 0 < k := lt_of_lt_of_le (by norm_num) hk.1
    have ht' := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (scales P hy ht).1).trans_le hi.1
    have hg : ga P z = k := by
      rw [← he]
      exact (ray_surface_iff P le_rfl _ hp v (hG hv).1.1).mp (hG hv)
    have hs := (radial_iff P z.1 ht').mpr ⟨u,hE hu,hx⟩
    have heq : outer P z.2 = k := le_antisymm
      (((mem_layerA P z).mp ⟨v,hG hv,k,hk,he⟩).2.2.trans_eq hg)
      (hg.symm.trans_le ((outer_iff P z).mpr (hs.trans_le hi.2)))
    have hy' : P.η + k * (v.2 - P.η) = z.2 := congrArg Prod.snd he
    have hz : v.2 = 0 := by
      apply mul_left_cancel₀ hp.ne'
      linarith only [hy',(outer_height P).mp heq]
    have hr : v.1 ∈ rim P := by
      change (v.1,0) ∈ surface P
      rw [← hz]
      exact hG hv
    have he' : k • v.1 = z.1 := congrArg Prod.fst he
    have hkt := ((radial_iff P z.1 hp).mpr ⟨v.1,hr,he'⟩).symm.trans hs
    rw [← hkt] at hx
    have hxu := smul_right_injective Plane hp.ne' (he'.trans hx.symm)
    exact ⟨v,⟨hv,hxu.symm ▸ hu,hz⟩,k,hk,he⟩
  · rintro ⟨v,⟨hv,hu,hz⟩,k,hk,he⟩
    have hy : P.η + k * (0 - P.η) = z.2 := by
      rw [← hz]
      exact congrArg Prod.snd he
    have h₀ : 0 ≤ z.2 := by linarith only [hy,mul_le_mul_of_nonneg_right hk.2 P.pos.le]
    have h₁ : z.2 ≤ P.η/2 := by linarith only [hy,mul_le_mul_of_nonneg_right hk.1 P.pos.le]
    exact ⟨⟨v,hv,k,hk,he⟩,h₀,h₁,v.1,hu,k,
      ⟨(scales P h₀ h₁).2.1.trans hk.1,((outer_height P).mpr hy).symm.le⟩,congrArg Prod.fst he⟩

theorem layerB_sector {G : Set Point} {E : Set Plane} (hb : HeightBound P)
    (hG : G ⊆ surface P) (hE : E ⊆ rim P) :
    layerB P G ∩ sector P E = layerB P (G ∩ liftRim E) := by
  ext z
  constructor
  · rintro ⟨⟨v,hv,k,hk,he⟩,hy,ht,u,hu,t,hi,hx⟩
    have hp := (k₀_range P (hG hv).1.1).1.trans_le hk.1
    have ht' := (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3) (scales P hy ht).1).trans_le hi.1
    have hs := (radial_iff P z.1 ht').mpr ⟨u,hE hu,hx⟩
    have hb' := ((mem_layerB P hb z).mp ⟨v,hG hv,k,hk,he⟩).2.2
    have heq := le_antisymm hi.1 (hs.symm.trans_le ((inner_iff P z).mp hb'))
    have he' : ray (-3 * P.η) (-P.η) t (u,0) = z :=
      Prod.ext hx ((inner_height P).mp heq)
    have hv' : v = (u,0) :=
      (ray_unique P (below P) (hG hv) (hE hu) hp ht' (he.trans he'.symm)).2
    subst v
    exact ⟨_,⟨hv,hu,rfl⟩,k,hk,he⟩
  · rintro ⟨v,⟨hv,hu,hz⟩,k,hk,he⟩
    have hy : -P.η + k * (0 - -3 * P.η) = z.2 := by
      rw [← hz]
      exact congrArg Prod.snd he
    have h₀ : 0 ≤ z.2 := by
      rw [← he]
      exact (ray_above P (hG hv).1.1 k).mp hk.1
    have h₁ : z.2 ≤ P.η/2 := by linarith only [hy,mul_le_mul_of_nonneg_right hk.2 P.pos.le]
    exact ⟨⟨v,hv,k,hk,he⟩,h₀,h₁,v.1,hu,k,
      ⟨((inner_height P).mpr hy).le,hk.2.trans (scales P h₀ h₁).2.2.1⟩,congrArg Prod.fst he⟩

omit [Fintype ι] [Nonempty ι] in
theorem mirror_ray {v : Point} (hv : 0 ≤ v.2) :
    ∃ t ∈ Ioo (0:ℝ) 1, ray (-P.η) (-P.η) t (q P v) = (r P v,0) := by
  obtain ⟨hp,ht⟩ := k₀_range P hv
  refine ⟨2*k₀ P v, ⟨mul_pos two_pos hp, by linarith only [ht]⟩, ?_⟩
  rw [← r_eq P hv, (q_eq P v).2]
  apply Prod.ext
  · simp only [ray, smul_smul, show 2*k₀ P v*(1/2) = k₀ P v by ring]
  · simp only [ray]
    ring

def mirror (z : Point) : Point := (z.1,-z.2)

def solid : Set Point :=
  {z | ∀ i, P.n i z.1 + P.a i * |z.2| ≤ P.c i}

omit [Fintype ι] [Nonempty ι] in
theorem halves : solid P = upper P ∪ mirror '' upper P := by
  ext z
  constructor
  · intro hz
    rcases le_total 0 z.2 with hy|hy
    · exact Or.inl ⟨hy,fun i => by simpa only [abs_of_nonneg hy] using hz i⟩
    · refine Or.inr ⟨(z.1,-z.2),⟨neg_nonneg.mpr hy,?_⟩,?_⟩
      · intro i
        simpa only [abs_of_nonpos hy] using hz i
      · simp only [mirror,neg_neg,Prod.mk.eta]
  · rintro (⟨hy,hz⟩|⟨v,⟨hy,hv⟩,rfl⟩) i
    · rw [abs_of_nonneg hy]
      exact hz i
    · simp only [mirror, abs_neg, abs_of_nonneg hy]
      exact hv i

private theorem sweep_union {κ : Type*} (d e : ℝ) (I : Point → Set ℝ) (G : κ → Set Point) :
    sweep d e I (⋃ i, G i) = ⋃ i, sweep d e I (G i) := by
  ext z
  constructor
  · rintro ⟨v,hv,h⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hv
    exact mem_iUnion.mpr ⟨i,v,hi,h⟩
  · intro hz
    obtain ⟨i,v,hi,h⟩ := mem_iUnion.mp hz
    exact ⟨v,mem_iUnion.mpr ⟨i,hi⟩,h⟩

/-- No restriction on the number of boundary pieces. Face shapes, cube
    incidences and the contact graph of the input are separate questions. -/
theorem full_coverage {κ τ : Type*} (hb : HeightBound P)
    (G : κ → Set Point) (E : τ → Set Plane)
    (hG : (⋃ i, G i) = surface P) (hE : (⋃ j, E j) = rim P) :
    let pieces := (⋃ i, layerA P (G i)) ∪ (⋃ i, layerB P (G i)) ∪ (⋃ j, sector P (E j))
    solid P = pieces ∪ mirror '' pieces := by
  rw [halves P]
  have h : upper P = (⋃ i, layerA P (G i)) ∪ (⋃ i, layerB P (G i)) ∪ (⋃ j, sector P (E j)) := by
    rw [coverage P hb, belt_sectors P E hE, ← hG, layerA, layerB, sweep_union, sweep_union]
    rfl
  rw [h]

#print axioms gauge_le
#print axioms ray_surface_iff
#print axioms ray_recover
#print axioms ray_unique
#print axioms q_eq
#print axioms r_eq
#print axioms gb_positive
#print axioms section_scaled
#print axioms mem_layerA
#print axioms mem_layerB
#print axioms r_injective
#print axioms r_image
#print axioms strict_gap
#print axioms mem_Q
#print axioms first_cover
#print axioms second_cover
#print axioms belt_fill
#print axioms coverage
#print axioms layerA_inter
#print axioms layerB_inter
#print axioms cross_inter
#print axioms radial_iff
#print axioms belt_radial
#print axioms belt_sectors
#print axioms sector_inter
#print axioms layerA_sector
#print axioms layerB_sector
#print axioms mirror_ray
#print axioms halves
#print axioms full_coverage

end
end PolyHex.Reflection
