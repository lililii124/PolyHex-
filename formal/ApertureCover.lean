import Aperture

/-!
# Covering a marked triangle by the cap and its seven surrounding triangles

The projection is unnecessary for this argument. Insert r in abc, then
q in abr and s in acr. The last point p lies on ar. Its insertion on
both sides leaves two triangles of the opening and all seven ring cells.
-/

namespace PolyHex.Aperture
open Set Projection StellarMap

def tri (a b c : X) : Set X := convexHull ℝ {a,b,c}

theorem tri_range (t : Fin 3 → X) :
    convexHull ℝ (range t) = tri (t 0) (t 1) (t 2) := by
  apply congrArg (convexHull ℝ)
  ext x
  simp only [mem_range,Fin.exists_fin_succ,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,
    mem_insert_iff,mem_singleton_iff]
  simp [eq_comm]

theorem flip (a b c : X) : tri a b c = tri a c b := by
  apply congrArg (convexHull ℝ)
  ext x
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem first (a b c : X) : tri a b c = tri b a c := by
  unfold tri
  rw [insert_comm]

theorem rotate (a b c : X) : tri a b c = tri b c a := by
  rw [first,flip b]

private theorem fan (a b c y : X) (w : Fin 3 → ℝ) (hw : w ∈ stdSimplex ℝ (Fin 3))
    (eq : evaluate ![a,b,c] w = y) {x} (hx : x ∈ tri a b c) :
    x ∈ tri y b c ∨ x ∈ tri a y c ∨ (0 < w 2 ∧ x ∈ tri a b y) := by
  have h : x ∈ convexHull ℝ (range ![a,b,c]) := by
    rw [tri_range]
    exact hx
  rw [← cover_hull _ hw,mem_iUnion₂] at h
  obtain ⟨i,hi,hit⟩ := h
  rw [child_hull _ hw hi,tri_range] at hit
  subst y
  fin_cases i
  · exact Or.inl hit
  · exact Or.inr (Or.inl hit)
  · exact Or.inr (Or.inr ⟨hi,hit⟩)

theorem q_weight (t : Fin 3 → X) :
    evaluate ![t 0,t 1,corner t 2] ![4/21,1/6,9/14] = corner t 1 := by
  funext i
  simp [corner,coeff,evaluate_apply,Fin.sum_univ_three,smul_eq_mul]
  ring

theorem s_weight (t : Fin 3 → X) :
    evaluate ![t 0,t 2,corner t 2] ![4/21,1/6,9/14] = corner t 3 := by
  funext i
  simp [corner,coeff,evaluate_apply,Fin.sum_univ_three,smul_eq_mul]
  ring

theorem p_weight (t : Fin 3 → X) (y : X) :
    evaluate ![t 0,corner t 2,y] ![2/7,5/7,0] = corner t 0 := by
  funext i
  simp [corner,coeff,evaluate_apply,Fin.sum_univ_three,smul_eq_mul]
  ring

theorem cap_tri (t : Fin 3 → X) (i j k : Fin 4) :
    tri (corner t i) (corner t j) (corner t k) ⊆ cap t := by
  apply convexHull_mono
  exact insert_subset (mem_range_self _) (insert_subset (mem_range_self _)
    (singleton_subset_iff.mpr (mem_range_self _)))

theorem cap_sub (t : Fin 3 → X) : cap t ⊆ convexHull ℝ (range t) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro x ⟨j,rfl⟩
  exact corner_mem t j

theorem ring_sub (t : Fin 3 → X) (k : Fin 7) : ring t k ⊆ convexHull ℝ (range t) := by
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro x ⟨i,rfl⟩
  rcases ring_source t k i with h | ⟨j,eq⟩
  · exact subset_convexHull ℝ _ h
  · exact eq ▸ corner_mem t j

theorem cover_iff (t : Fin 3 → X) (x : X) :
    x ∈ convexHull ℝ (range t) ↔ x ∈ cap t ∨ ∃ k, x ∈ ring t k := by
  constructor
  · intro hx
    rw [tri_range] at hx
    have hr : coeff 2 ∈ stdSimplex ℝ (Fin 3) :=
      ⟨fun i => (coeff_pos 2 i).le,coeff_sum 2⟩
    have er : evaluate ![t 0,t 1,t 2] (coeff 2) = corner t 2 := by
      rw [show ![t 0,t 1,t 2] = t by funext i; fin_cases i <;> rfl]
      rfl
    have hq : ![4/21,1/6,9/14] ∈ stdSimplex ℝ (Fin 3) := by
      constructor
      · intro i
        fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_three]
    have hp : ![2/7,5/7,0] ∈ stdSimplex ℝ (Fin 3) := by
      constructor
      · intro i
        fin_cases i <;> norm_num
      · norm_num [Fin.sum_univ_three]
    rcases fan _ _ _ _ _ hr er hx with bc|ac|⟨_,ab⟩
    · refine Or.inr ⟨1,?_⟩
      rw [ring,tri_range]
      rw [rotate] at bc
      exact bc
    · rw [flip] at ac
      rcases fan _ _ _ _ _ hq (s_weight t) ac with cs|as'|⟨_,ca⟩
      · refine Or.inr ⟨6,?_⟩
        rw [ring,tri_range]
        rw [first] at cs
        exact cs
      · rw [flip] at as'
        rcases fan _ _ _ _ _ hp (p_weight t _) as' with inside|aps|⟨bad,_⟩
        · exact Or.inl (cap_tri t 0 2 3 inside)
        · refine Or.inr ⟨4,?_⟩
          rw [ring,tri_range]
          exact aps
        · exact (lt_irrefl (0:ℝ) bad).elim
      · refine Or.inr ⟨2,?_⟩
        rw [ring,tri_range]
        rw [first] at ca
        exact ca
    · rcases fan _ _ _ _ _ hq (q_weight t) ab with bq|aq|⟨_,abq⟩
      · refine Or.inr ⟨5,?_⟩
        rw [ring,tri_range]
        rw [rotate] at bq
        exact bq
      · rw [flip] at aq
        rcases fan _ _ _ _ _ hp (p_weight t _) aq with inside|apq|⟨bad,_⟩
        · exact Or.inl (cap_tri t 0 2 1 inside)
        · refine Or.inr ⟨3,?_⟩
          rw [ring,tri_range]
          rw [flip] at apq
          exact apq
        · exact (lt_irrefl (0:ℝ) bad).elim
      · refine Or.inr ⟨0,?_⟩
        rw [ring,tri_range]
        exact abq
  · rintro (h|⟨k,h⟩)
    · exact cap_sub t h
    · exact ring_sub t k h

theorem cover (t : Fin 3 → X) :
    convexHull ℝ (range t) = cap t ∪ ⋃ k, ring t k := by
  ext x
  rw [cover_iff,mem_union,mem_iUnion]

theorem image_cover (M : Hom) (t : Fin 3 → X) :
    F M '' convexHull ℝ (range t) = F M '' cap t ∪ ⋃ k, F M '' ring t k := by
  rw [cover,image_union,image_iUnion]

#print axioms cover_iff
#print axioms cover
#print axioms image_cover
#print axioms tri_range
#print axioms q_weight
#print axioms s_weight
#print axioms p_weight
#print axioms cap_tri
#print axioms cap_sub
#print axioms ring_sub

end PolyHex.Aperture
