import ReflectionSpace

/-!
# The radial quadrilateral of a reflected belt

The four cuts are ordered by the coordinate faces of a cube. Their
incident edge starts at vertex 3, 1, 0 or 2 respectively and follows
the cyclic order of the profile. Every other vertex is strictly inside.
-/
namespace PolyHex.Reflection
open Set
noncomputable section
variable {ι : Type*} (P : Supports ι)

def beltProfile : Fin 4 → ℝ × ℝ :=
  ![(1,0),(1/2,P.η/2),(1/3,0),(1/2,-P.η/2)]

def beltEdge : Fin 4 → Fin 4 := ![3,1,0,2]

def beltCut : Fin 4 → (ℝ × ℝ →ₗ[ℝ] ℝ) :=
  let t := P.η • LinearMap.fst ℝ ℝ ℝ
  let y := LinearMap.snd ℝ ℝ ℝ
  ![y-t,(3:ℝ) • t-y,-t-y,(3:ℝ) • t+y]

def beltRhs : Fin 4 → ℝ := ![-P.η,P.η,-P.η,P.η]

def beltDomain : Set (ℝ × ℝ) := {z | ∀ f, beltRhs P f ≤ beltCut P f z}

theorem beltProfile_support (f i : Fin 4) :
    if i = beltEdge f ∨ i = beltEdge f + 1 then
      beltCut P f (beltProfile P i) = beltRhs P f
    else beltRhs P f < beltCut P f (beltProfile P i) := by
  fin_cases f <;> fin_cases i <;>
    first | rw [if_pos (by decide)] | rw [if_neg (by decide)]
  all_goals norm_num [beltProfile,beltCut,beltRhs] <;> linarith only [P.pos]

theorem beltProfile_mem (i : Fin 4) : beltProfile P i ∈ beltDomain P := by
  intro f
  have h := beltProfile_support P f i
  split at h
  · exact h.ge
  · exact h.le

theorem beltDomain_convex : Convex ℝ (beltDomain P) := by
  intro z hz w hw a b ha hb hab f
  exact (convex_halfSpace_ge (beltCut P f).isLinear (beltRhs P f)) (hz f) (hw f) ha hb hab

theorem beltDomain_iff (t y : ℝ) :
    (t,y) ∈ beltDomain P ↔ inner P |y| ≤ t ∧ t ≤ outer P |y| := by
  have lo : inner P |y| ≤ t ↔ |y| ≤ (3*t-1)*P.η := by
    rw [inner,div_le_iff₀ (by norm_num : (0:ℝ) < 3),← div_le_iff₀ P.pos]
    constructor <;> intro h <;> linarith only [h]
  have hi : t ≤ outer P |y| ↔ |y| ≤ (1-t)*P.η := by
    rw [outer,← div_le_iff₀ P.pos]
    constructor <;> intro h <;> linarith only [h]
  rw [lo,hi,abs_le,abs_le]
  constructor
  · intro h
    have a := h 0
    have b := h 1
    have c := h 2
    have d := h 3
    norm_num [beltCut,beltRhs] at a b c d
    exact ⟨⟨by linarith only [d],by linarith only [b]⟩,
      by linarith only [a],by linarith only [c]⟩
  · rintro ⟨⟨a,b⟩,c,d⟩ f
    fin_cases f <;> norm_num [beltCut,beltRhs] <;> linarith only [a,b,c,d]

theorem beltDomain_height {t y : ℝ} (h : (t,y) ∈ beltDomain P) : |y| ≤ P.η/2 := by
  obtain ⟨lo,hi⟩ := (beltDomain_iff P t y).mp h
  rw [inner] at lo
  rw [outer] at hi
  have bound : |y| / P.η ≤ 1/2 := by linarith only [lo,hi]
  linarith only [(div_le_iff₀ P.pos).mp bound]

theorem beltDomain_pos {t y : ℝ} (h : (t,y) ∈ beltDomain P) : 0 < t := by
  have lo := (beltDomain_iff P t y).mp h
  exact (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/3)
    (scales P (abs_nonneg y) (beltDomain_height P h)).1).trans_le lo.1

private theorem belt_levels {y : ℝ} (hy : |y| ≤ P.η/2) :
    (inner P |y|,y) ∈ convexHull ℝ (range (beltProfile P)) ∧
    (outer P |y|,y) ∈ convexHull ℝ (range (beltProfile P)) := by
  let H := convexHull ℝ (range (beltProfile P))
  have gen (i) : beltProfile P i ∈ H := subset_convexHull ℝ _ (mem_range_self i)
  let s := 2 * (|y| / P.η)
  have pos : 0 ≤ s := mul_nonneg two_pos.le (div_nonneg (abs_nonneg _) P.pos.le)
  have rem : 0 ≤ 1-s := by
    have le : |y| / P.η ≤ 1/2 := (div_le_iff₀ P.pos).mpr (by linarith only [hy])
    unfold s
    linarith only [le]
  obtain ⟨b,hb,eq⟩ : ∃ b : ℝ, (1/2,b) ∈ H ∧ s*b = y := by
    rcases le_total 0 y with h|h
    · refine ⟨P.η/2,gen 1,?_⟩
      rw [show s = 2 * (y / P.η) by simp only [s,abs_of_nonneg h]]
      field_simp [P.pos.ne']
    · refine ⟨-P.η/2,gen 3,?_⟩
      rw [show s = 2 * (-y / P.η) by simp only [s,abs_of_nonpos h]]
      field_simp [P.pos.ne']
  have level (t : ℝ) (ht : (t,0) ∈ H) : ((1-s)*t+s*(1/2),y) ∈ H := by
    have h := (convex_convexHull ℝ (range (beltProfile P))) ht hb rem pos (sub_add_cancel 1 s)
    change ((1-s)*t+s*(1/2),(1-s)*0+s*b) ∈ H at h
    rwa [mul_zero,zero_add,eq] at h
  constructor
  · rw [show inner P |y| = (1-s)*(1/3)+s*(1/2) by unfold inner s; ring]
    exact level _ (gen 2)
  · rw [show outer P |y| = (1-s)*1+s*(1/2) by unfold outer s; ring]
    exact level _ (gen 0)

theorem beltDomain_hull : beltDomain P = convexHull ℝ (range (beltProfile P)) := by
  refine Subset.antisymm ?_ (convexHull_min (range_subset_iff.mpr (beltProfile_mem P))
    (beltDomain_convex P))
  rintro ⟨t,y⟩ h
  obtain ⟨lo,hi⟩ := belt_levels P (beltDomain_height P h)
  obtain ⟨a,b,ha,hb,one,eq⟩ := Icc_subset_segment ((beltDomain_iff P t y).mp h)
  have hit := (convex_convexHull ℝ (range (beltProfile P))) lo hi ha hb one
  change (a * inner P |y| + b * outer P |y|, a*y + b*y) ∈ _ at hit
  change a * inner P |y| + b * outer P |y| = t at eq
  rwa [eq,← add_mul,one,one_mul] at hit

#print axioms beltProfile
#print axioms beltEdge
#print axioms beltCut
#print axioms beltRhs
#print axioms beltDomain
#print axioms beltProfile_support
#print axioms beltProfile_mem
#print axioms beltDomain_convex
#print axioms beltDomain_iff
#print axioms beltDomain_height
#print axioms beltDomain_pos
#print axioms beltDomain_hull
end
end PolyHex.Reflection
