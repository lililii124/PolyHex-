import ToppRim

namespace PolyHex.Topp
open Set Prescribed Cubical
open scoped Classical

noncomputable def pointEdge (x : X) (S : Set X) : Bit := if x ∈ S then 1 else 0

theorem opposite_pair_edge (x : X) {v : Fin 4 → X} (ind : AffineIndependent ℝ v)
    (miss : x ∉ range v) (i j : Fin 4) (ne : i ≠ j)
    (a : x ∈ opposite v i) (b : x ∈ opposite v j) :
    ∃ p q, x ∈ openSegment ℝ (v p) (v q) ∧ (∀ k, k ≠ i → k ≠ j → k = p ∨ k = q) := by
  obtain ⟨p,q,other⟩ := (by decide : ∀ i j : Fin 4, i ≠ j →
    ∃ p q : Fin 4, ∀ k, k ≠ i → k ≠ j → k = p ∨ k = q) i j ne
  refine ⟨p,q,?_,other⟩
  apply mem_openSegment_of_ne_left_right (fun e => miss ⟨p,e⟩) (fun e => miss ⟨q,e⟩)
  have h := (opposite_facet ind i).1
  have g := (opposite_facet ind j).1
  have here : x ∈ opposite v i ∩ opposite v j := ⟨a,b⟩
  rw [PyramidFaces.generated_by_vertices (h.2.2.1.inter g.2.2.1) (h.2.2.2.inter g.2.2.2)] at here
  rw [← convexHull_pair]
  refine convexHull_mono ?_ here
  rintro _ ⟨⟨k,rfl⟩,ki,kj⟩
  rcases other k ((opposite_vertex ind k i).mp ki) ((opposite_vertex ind k j).mp kj)
    with rfl|rfl <;> simp

theorem no_three (x : X) {v : Fin 4 → X} (ind : AffineIndependent ℝ v)
    (miss : x ∉ range v) (i j k : Fin 4) (a : x ∈ opposite v i)
    (b : x ∈ opposite v j) (c : x ∈ opposite v k) :
    i = j ∨ i = k ∨ j = k := by
  by_cases ij : i = j
  · exact Or.inl ij
  by_cases ik : i = k
  · exact Or.inr (.inl ik)
  by_cases jk : j = k
  · exact Or.inr (.inr jk)
  obtain ⟨p,q,h,other⟩ := opposite_pair_edge x ind miss i j ij a b
  have ex := (opposite_facet ind k).1.2.2.2
  have m (s : Fin 4) : v s ∈ Tet v := subset_convexHull ℝ _ (mem_range_self _)
  obtain ⟨r,s⟩ := ex.2 (m p) (m q) c h
  rcases other k (Ne.symm ik) (Ne.symm jk) with rfl|rfl
  · exact ((opposite_vertex ind _ _).mp r rfl).elim
  · exact ((opposite_vertex ind _ _).mp s rfl).elim

private theorem tri_point {x : X} {t : Fin 3 → X} (ind : AffineIndependent ℝ t)
    (miss : x ∉ range t) {i j} (h : x ∈ openSegment ℝ (t i) (t j))
    (edge : IsExtreme ℝ (Tri t) (segment ℝ (t i) (t j))) :
    rim (pointEdge x) (Tri t) = 1 := by
  have hx := openSegment_subset_segment ℝ (t i) (t j) h
  have m (a) : t a ∈ Tri t := subset_convexHull ℝ _ (mem_range_self _)
  have ends (a) (ha : t a ∈ segment ℝ (t i) (t j)) : a = i ∨ a = j := by
    have ex : t a ∈ (Tri t).extremePoints ℝ := by
      rw [Tri,FlagContact.simplex_vertices ind]
      exact mem_range_self _
    have e := inter_extremePoints_subset_extremePoints_of_subset edge.1 ⟨ha,ex⟩
    rw [← convexHull_pair] at e
    simpa only [mem_insert_iff,mem_singleton_iff,ind.injective.eq_iff] using
      (extremePoints_convexHull_subset e)
  have ne : i ≠ j := by
    rintro rfl
    rw [segment_same] at hx
    exact miss ⟨i,(show x = t i from hx).symm⟩
  have test (a b : Fin 3) (n : a ≠ b) :
      pointEdge x (segment ℝ (t a) (t b)) =
        if (a = i ∨ a = j) ∧ (b = i ∨ b = j) then 1 else 0 := by
    have iff : x ∈ segment ℝ (t a) (t b) ↔ (a = i ∨ a = j) ∧ (b = i ∨ b = j) := by
      constructor
      · intro g
        have op := mem_openSegment_of_ne_left_right
          (fun e => miss ⟨a,e⟩) (fun e => miss ⟨b,e⟩) g
        have both := edge.2 (m a) (m b) hx op
        exact ⟨ends a both.1,ends b both.2⟩
      · rintro ⟨ha,hb⟩
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        · exact (n rfl).elim
        · exact hx
        · rwa [segment_symm]
        · exact (n rfl).elim
    simp only [pointEdge,iff]
  rw [rim_eval _ ind,test 0 1 (by decide),test 1 2 (by decide),test 2 0 (by decide)]
  clear test
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

theorem rim_point {K : Set X} {n : ℕ} (C : TetCover n K) (x : X)
    (miss : ∀ i, x ∉ range (C.v i))
    (hit : ∃ i, ∃ j k : Fin 4, j ≠ k ∧ x ∈ opposite (C.v i) j ∧ x ∈ opposite (C.v i) k)
    {S : Set X} (hs : ∃ i, Facet (Tet (C.v i)) S) :
    rim (pointEdge x) S = pointEdge x S := by
  obtain ⟨i,j,k,ne,a,b⟩ := hit
  obtain ⟨p,q,h,_⟩ := opposite_pair_edge x (C.rank i) (miss i) j k ne a b
  obtain ⟨l,f⟩ := hs
  obtain ⟨m,rfl,_⟩ := (tet_facet_iff (C.rank l) S).mp f
  let t := C.v l ∘ m.succAbove
  have eq : Tri t = opposite (C.v l) m := by
    rw [Tri,show t = C.v l ∘ m.succAbove from rfl,range_comp,Fin.range_succAbove,
      compl_eq_univ_diff,opposite]
  have ind : AffineIndependent ℝ t := (C.rank l).comp_embedding
    (⟨m.succAbove,Fin.succAbove_right_injective⟩ : Fin 3 ↪ Fin 4)
  rw [← eq] at f ⊢
  by_cases xt : x ∈ Tri t
  · rw [pointEdge,if_pos xt]
    have sf := f.1.2.2.2
    have vertex (u) : C.v i u ∈ Tet (C.v i) := subset_convexHull ℝ _ (mem_range_self _)
    have common := ((C.meet i l).2 (vertex p) (vertex q)
      ⟨(opposite_facet (C.rank i) j).1.2.2.2.1 a,sf.1 xt⟩ h)
    have inT := sf.2 common.1.2 common.2.2 xt h
    have lift (u) (hu : C.v i u ∈ Tri t) : C.v i u ∈ range t := by
      have ext : C.v i u ∈ (Tet (C.v i)).extremePoints ℝ := by
        rw [Tet,FlagContact.simplex_vertices (C.rank i)]
        exact mem_range_self _
      have c := (C.meet l i).extremePoints_subset_extremePoints
        (inter_extremePoints_subset_extremePoints_of_subset inter_subset_right ⟨⟨sf.1 hu,vertex u⟩,ext⟩)
      exact extremePoints_convexHull_subset
        (inter_extremePoints_subset_extremePoints_of_subset sf.1 ⟨hu,c⟩)
    obtain ⟨u,hu⟩ := lift p inT.1
    obtain ⟨v,hv⟩ := lift q inT.2
    have edge : IsExtreme ℝ (Tri t) (segment ℝ (C.v i p) (C.v i q)) := by
      rw [← convexHull_pair]
      have e := PyramidFaces.subset_extreme (C.rank i)
        (show ({C.v i p,C.v i q} : Set X) ⊆ range (C.v i) by
          simp only [insert_subset_iff,singleton_subset_iff]; exact ⟨mem_range_self _,mem_range_self _⟩)
      have ex := FlagContact.contact_down (C.meet l i) sf e
      have sub := convexHull_min
        (show ({C.v i p,C.v i q} : Set X) ⊆ Tri t by
          simp only [insert_subset_iff,singleton_subset_iff]; exact inT) f.1.2.2.1
      rw [inter_eq_self_of_subset_right sub] at ex
      exact ex
    rw [← hu,← hv] at h edge
    exact tri_point ind (fun ⟨u,eu⟩ => miss l ⟨_,eu⟩) h edge
  · have r : pointEdge x (Tri t) = 0 := if_neg xt
    rw [r]
    exact rim_edges _ ⟨t,ind,rfl⟩ (fun _ hy _ hz => if_neg
      (fun m => xt (f.1.2.2.1.segment_subset hy hz m)))

#print axioms no_three
#print axioms rim_point
end PolyHex.Topp
