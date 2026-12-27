import PeakLateral

/-!
# The four lateral facets of a merged pyramid

Every proper face avoiding the apex lies in the prescribed base. A
proper face containing the apex has a proper trace on that base, hence
is contained in the cone over some side. The four cones are distinct
and maximal. The temporary diagonal is absent from the facet list.
-/

namespace PolyHex.Prescribed
open Cubical Set

theorem Quad.extreme_in_side (g : Quad) {B : Set X} (cv : Convex ℝ B)
    (ex : IsExtreme ℝ g.body B) (miss : ¬ g.body ⊆ B) :
    ∃ i, B ⊆ segment ℝ (g.v i) (g.v (i+1)) := by
  by_cases h : ∃ x ∈ B, ∀ k, g.v k ≠ x
  · obtain ⟨x,hx,nov⟩ := h
    obtain ⟨i,eq,_⟩ := g.proper_side cv ex miss hx nov
    exact ⟨i,eq.subset⟩
  push_neg at h
  rcases B.eq_empty_or_nonempty with empty|ne
  · exact ⟨0,by rw [empty]; exact empty_subset _⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨i,eq⟩ := h x hx
  refine ⟨i,?_⟩
  intro y hy
  let m := (1/2:ℝ) • x + (1/2:ℝ) • y
  have between : m ∈ openSegment ℝ x y := ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
  obtain ⟨k,ek⟩ := h m (cv.openSegment_subset hx hy between)
  have extreme := g.corners k
  rw [ek] at extreme
  obtain ⟨a,b⟩ := extreme.2 (ex.1 hx) (ex.1 hy) between
  rw [b,← a,← eq]
  exact left_mem_segment ℝ _ _

namespace Peaks
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {A : Set (Fin F)} {z : Fin F → X}
  (p : Peaks t A z) {f : Fin F}

def side (_p : Peaks t A z) (f : Fin F) (i : Fin 4) : Set X :=
  peak (z f) (segment ℝ ((Q.quad f).v i) ((Q.quad f).v (i+1)))

theorem side_hull (f : Fin F) (i : Fin 4) :
    Tri ![z f,(Q.quad f).v i,(Q.quad f).v (i+1)] = p.side f i := by
  rw [side,peak,← convexHull_pair,PyramidFaces.insert_hull,Tri]
  simp only [Matrix.range_cons,range_eq_empty,singleton_union,union_empty]

include p in
theorem apex_not_base (hf : f ∈ A) : z f ∉ (Q.quad f).body :=
  fun hz => ((Q.skin _).mpr ⟨f,hz⟩).2 (p.inside f hf)

include p in
theorem apex_not_span (hf : f ∈ A) : z f ∉ affineSpan ℝ (range (Q.quad f).v) := by
  intro mem
  obtain ⟨u,hu,r,hr,hit⟩ := ConeSimplex.span_witness mem
  have apex : z f ∈ peak (z f) (Q.quad f).body := subset_convexHull ℝ _ (mem_insert _ _)
  have line : (1-r) • z f + r • u ∈ openSegment ℝ (z f) u :=
    ⟨_,_,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩
  exact p.apex_not_base hf ((p.base_extreme hf).2 apex (peak_base _ _ hu) hit line).1

include p in
theorem side_independent (hf : f ∈ A) (i : Fin 4) :
    AffineIndependent ℝ ![z f,(Q.quad f).v i,(Q.quad f).v (i+1)] := by
  apply affineIndependent_iff_not_collinear_set.mpr
  intro col
  have ne : (Q.quad f).v i ≠ (Q.quad f).v (i+1) :=
    fun e => (by decide : ∀ i : Fin 4, i ≠ i+1) _ ((Q.quad f).inj e)
  apply p.apex_not_span hf
  have sub : ({(Q.quad f).v i,(Q.quad f).v (i+1)} : Set X) ⊆ range (Q.quad f).v :=
    insert_subset (mem_range_self _) (singleton_subset_iff.mpr (mem_range_self _))
  apply affineSpan_mono ℝ sub
  exact col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne

theorem side_trace (hf : f ∈ A) (i : Fin 4) :
    p.side f i ∩ (Q.quad f).body = Q.edge (Q.face_edge f i) := by
  rw [Q.face_edge_eq]
  refine Set.Subset.antisymm ?_ (subset_inter (peak_base _ _) ((Q.quad f).sides i).1)
  rintro x ⟨hx,hb⟩
  apply (Q.quad f).peak_project (p.full hf) (convex_segment _ _) ((Q.quad f).sides i).1 hb
    (show (0:ℝ) < 1 from zero_lt_one)
  rw [one_smul,add_sub_cancel]
  exact hx

theorem side_extreme (hf : f ∈ A) (i : Fin 4) :
    IsExtreme ℝ (peak (z f) (Q.quad f).body) (p.side f i) :=
  (Q.quad f).peak_lateral (p.full hf) (convex_segment _ _) ((Q.quad f).sides i)

theorem side_subset_iff (hf : f ∈ A) (i j : Fin 4) :
    p.side f i ⊆ p.side f j ↔ i = j := by
  refine ⟨fun s => Q.distinct f (Q.edge_inclusion ?_),by rintro rfl; exact Set.Subset.rfl⟩
  rw [← p.side_trace hf,← p.side_trace hf]
  exact inter_subset_inter s Set.Subset.rfl

theorem side_injective (hf : f ∈ A) : Function.Injective (p.side f) :=
  fun i j eq => (p.side_subset_iff hf i j).mp eq.subset

theorem side_proper (hf : f ∈ A) (i : Fin 4) :
    ProperFace (peak (z f) (Q.quad f).body) (p.side f i) := by
  refine ⟨⟨z f,subset_convexHull ℝ _ (mem_insert _ _)⟩,?_,convex_convexHull ℝ _,
    p.side_extreme hf i⟩
  intro eq
  have m := Q.diag_body diag f
  exact Q.diag_off_edges diag f _ ((p.side_trace hf i).subset
    ⟨eq.symm.subset (peak_base _ _ m),m⟩)

theorem side_not_base (hf : f ∈ A) (i : Fin 4) :
    ¬p.side f i ⊆ (Q.quad f).body :=
  fun s => p.apex_not_base hf (s (subset_convexHull ℝ _ (mem_insert _ _)))

theorem side_frontier (hf : f ∈ A) (i : Fin 4) :
    p.side f i ∩ frontier K = Q.edge (Q.face_edge f i) := by
  rw [← p.side_trace hf i,← p.frontier_eq hf,← inter_assoc,
    inter_eq_self_of_subset_left (p.side_extreme hf i).1]

theorem proper_cases (_hf : f ∈ A) {S : Set X} (h : ProperFace (peak (z f) (Q.quad f).body) S) :
    S ⊆ (Q.quad f).body ∨ ∃ i, S ⊆ p.side f i := by
  have gen := PyramidFaces.generated_by_vertices h.2.2.1 h.2.2.2
  by_cases hit : z f ∈ S
  · have miss : ¬ (Q.quad f).body ⊆ (Q.quad f).body ∩ S := by
      intro incl
      exact h.2.1 (Set.Subset.antisymm h.2.2.2.1
        (convexHull_min (insert_subset hit (incl.trans inter_subset_right)) h.2.2.1))
    have ex : IsExtreme ℝ (Q.quad f).body ((Q.quad f).body ∩ S) := by
      refine ⟨inter_subset_left,?_⟩
      intro x hx y hy w hw line
      obtain ⟨xs,ys⟩ := h.2.2.2.2 (peak_base _ _ hx) (peak_base _ _ hy) hw.2 line
      exact ⟨⟨hx,xs⟩,hy,ys⟩
    obtain ⟨i,sub⟩ := (Q.quad f).extreme_in_side ((Q.quad f).convex.inter h.2.2.1) ex miss
    refine Or.inr ⟨i,?_⟩
    rw [gen]
    apply convexHull_mono
    rintro x ⟨(e|base),xs⟩
    · exact Or.inl e
    · exact Or.inr (sub ⟨base,xs⟩)
  · apply Or.inl
    rw [gen]
    refine convexHull_min ?_ (Q.quad f).convex
    rintro x ⟨(e|base),xs⟩
    · exact (hit (e ▸ xs)).elim
    · exact base

theorem side_facet (hf : f ∈ A) (i : Fin 4) :
    Facet (peak (z f) (Q.quad f).body) (p.side f i) := by
  refine ⟨p.side_proper hf i,?_⟩
  intro S h sub
  rcases p.proper_cases hf h with base|⟨j,s⟩
  · exact (p.side_not_base hf i (sub.trans base)).elim
  · have ij := (p.side_subset_iff hf i j).mp (sub.trans s)
    subst j
    exact Set.Subset.antisymm sub s

theorem facet_iff (hf : f ∈ A) (S : Set X) :
    Facet (peak (z f) (Q.quad f).body) S ↔
      S = (Q.quad f).body ∨ ∃ i, S = p.side f i := by
  constructor
  · intro h
    rcases p.proper_cases hf h.1 with base|⟨i,s⟩
    · exact Or.inl (h.2 _ (p.base_facet hf).1 base)
    · exact Or.inr ⟨i,h.2 _ (p.side_proper hf i) s⟩
  · rintro (rfl|⟨i,rfl⟩)
    · exact p.base_facet hf
    · exact p.side_facet hf i

include p in
theorem exterior_iff (hf : f ∈ A) {S : Set X}
    (h : Facet (peak (z f) (Q.quad f).body) S) :
    S ⊆ frontier K ↔ S = (Q.quad f).body := by
  constructor
  · intro ext
    rcases (p.facet_iff hf S).mp h with eq|⟨i,rfl⟩
    · exact eq
    · have vz : z f ∈ p.side f i := subset_convexHull ℝ _ (mem_insert _ _)
      exact ((ext vz).2 (p.inside f hf)).elim
  · intro eq
    exact fun x hx => (Q.skin x).mpr ⟨f,eq.subset hx⟩

#print axioms side_not_base
#print axioms side_frontier
#print axioms proper_cases
#print axioms side_facet
#print axioms facet_iff
#print axioms exterior_iff
#print axioms Quad.extreme_in_side
#print axioms side_hull
#print axioms apex_not_base
#print axioms apex_not_span
#print axioms side_independent
#print axioms side_trace
#print axioms side_extreme
#print axioms side_subset_iff
#print axioms side_injective
#print axioms side_proper

end Peaks
end PolyHex.Prescribed
