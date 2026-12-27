import SeamVertices
import StarVisibility

/-! Each direction of a prescribed seam contributes one neighboring vertex. -/

namespace PolyHex.Prescribed.Refined
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T) {v x y z : X}

variable {j k : Fin F × Bool} {p r : X}

private theorem split_segment (hv : v ∈ segment ℝ p r) (hx : x ∈ segment ℝ p r) :
    x ∈ segment ℝ p v ∨ x ∈ segment ℝ v r := by
  have full := mem_segment_iff_wbtw.mp hx
  rw [segment_eq_image_lineMap] at hv hx
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hv
  have order : Wbtw ℝ p (AffineMap.lineMap p r a) (AffineMap.lineMap p r b) ∨
      Wbtw ℝ p (AffineMap.lineMap p r b) (AffineMap.lineMap p r a) :=
    wbtw_or_wbtw_smul_vadd_of_nonneg p (r - p) ha.1 hb.1
  exact order.imp (fun h => h.mem_segment) (fun h => (full.trans_left_right h).mem_segment)

/-- On any seam, the star is contained in the hull of the apex and
    the old rim vertices on the seam. -/
theorem seam_subset_hull (v : X) (j k : Fin F × Bool) :
    t.star v ∩ (Q.triangle diag j ∩ Q.triangle diag k) ⊆
      convexHull ℝ (insert v (t.seamPoints v j k)) := by
  rintro x ⟨⟨i,hi,hx⟩,h⟩
  have face := (t.trace i j).inter (t.trace i k)
  rw [← Set.inter_inter_distrib_left] at face
  have cv : Convex ℝ (Tet (t.vertices i) ∩ (Q.triangle diag j ∩ Q.triangle diag k)) :=
    (convex_convexHull ℝ _).inter ((halfQuad_convex _ _ _).inter (halfQuad_convex _ _ _))
  have gen := PyramidFaces.generated_by_vertices cv face
  have hit : x ∈ Tet (t.vertices i) ∩ (Q.triangle diag j ∩ Q.triangle diag k) := ⟨hx,h⟩
  rw [gen] at hit
  refine convexHull_mono ?_ hit
  rintro y ⟨⟨a,ha⟩,hy,hq⟩
  by_cases e : y = v
  · exact Or.inl e
  exact Or.inr ⟨⟨⟨i,hi,hy⟩,⟨i,a,ha⟩,e⟩,hq⟩

private theorem one_side (eq : Q.triangle diag j ∩ Q.triangle diag k = segment ℝ p r)
    (ne : p ≠ r) (mid : v ∈ openSegment ℝ p r) :
    ∃ x ∈ t.seamPoints v j k, x ∈ segment ℝ p v ∧ x ∉ segment ℝ v r := by
  have close : v ∈ closure (openSegment ℝ p v) := by
    rw [closure_openSegment]
    exact right_mem_segment _ _ _
  obtain ⟨U,o,m,inc⟩ := t.incident_near v
  obtain ⟨z,hz,inner⟩ := mem_closure_iff.mp close U o m
  have mid' := openSegment_subset_segment ℝ _ _ mid
  have wz := mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ inner)
  have whole := mem_segment_iff_wbtw.mp mid'
  have zq : z ∈ Q.triangle diag j ∩ Q.triangle diag k := by
    rw [eq]
    exact (whole.trans_left wz).mem_segment
  have zK := t.closed.frontier_subset ((Q.triangle_skin diag _).mpr ⟨j,zq.1⟩)
  obtain ⟨i,hi⟩ := (t.cover z).mp zK
  have hit := t.seam_subset_hull v j k ⟨⟨i,inc z hz i hi,hi⟩,zq⟩
  by_contra! miss
  have sub : insert v (t.seamPoints v j k) ⊆ segment ℝ v r := by
    refine Set.insert_subset (left_mem_segment ℝ _ _) ?_
    intro x hx
    have xr : x ∈ segment ℝ p r := eq ▸ hx.2
    exact (split_segment mid' xr).elim (miss x hx) id
  have far := convexHull_min sub (convex_segment _ _) hit
  have same := (whole.trans_left_right wz).swap_left_iff.mp (mem_segment_iff_wbtw.mp far)
  rw [same] at inner
  have vp := (right_mem_openSegment_iff.mp inner)
  rw [vp] at mid ne
  exact ne (left_mem_openSegment_iff.mp mid)

/-- There is a rim vertex in either direction from the apex, even when
    the whole original side or diagonal is split many times elsewhere. -/
theorem seam_pair (hv : v ∈ t.Extra)
    (hj : v ∈ Q.triangle diag j) (hk : v ∈ Q.triangle diag k) (ne : j ≠ k) :
    ∃ x y, x ≠ y ∧ t.seamPoints v j k = {x,y} ∧ v ∈ openSegment ℝ x y := by
  obtain ⟨p,r,diff,eq,op,_⟩ := t.seam_segment hv hj hk ne
  obtain ⟨x,hx,left,far⟩ := one_side t eq diff op
  rw [segment_symm] at eq
  rw [openSegment_symm] at op
  obtain ⟨y,hy,right,_⟩ := one_side t eq diff.symm op
  rw [segment_symm] at right
  rw [openSegment_symm] at op
  have xy : x ≠ y := fun e => far (e.symm ▸ right)
  obtain ⟨d,_,line⟩ := t.seam_on_line hv hj hk ne
  refine ⟨x,y,xy,t.rim_line_pair inter_subset_left d line hx hy xy,?_⟩
  have mid := mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ _ _ op)
  have inSeg := ((mid.trans_right_left (mem_segment_iff_wbtw.mp right)).trans_left_right
    (mem_segment_iff_wbtw.mp left)).mem_segment
  rw [← insert_endpoints_openSegment] at inSeg
  rcases inSeg with a|b|h
  · exact (hx.1.2.2 a.symm).elim
  · exact (hy.1.2.2 b.symm).elim
  · exact h

/-- The star meets a prescribed seam in precisely the interval between
    the two neighboring old vertices. -/
theorem seam_trace (hv : v ∈ t.Extra)
    (hj : v ∈ Q.triangle diag j) (hk : v ∈ Q.triangle diag k) (ne : j ≠ k) :
    ∃ x y, x ≠ y ∧ t.seamPoints v j k = {x,y} ∧ v ∈ openSegment ℝ x y ∧
      t.star v ∩ (Q.triangle diag j ∩ Q.triangle diag k) = segment ℝ x y := by
  obtain ⟨x,y,xy,eq,op⟩ := t.seam_pair hv hj hk ne
  refine ⟨x,y,xy,eq,op,Set.Subset.antisymm ?_ ?_⟩
  · refine (t.seam_subset_hull v j k).trans (convexHull_min ?_ (convex_segment _ _))
    rw [eq]
    exact Set.insert_subset (openSegment_subset_segment ℝ _ _ op)
      (Set.insert_subset (left_mem_segment _ _ _) (Set.singleton_subset_iff.mpr
        (right_mem_segment _ _ _)))
  have hx : x ∈ t.seamPoints v j k := by rw [eq]; exact Or.inl rfl
  have hy : y ∈ t.seamPoints v j k := by rw [eq]; exact Or.inr rfl
  have cv : Convex ℝ (Q.triangle diag j ∩ Q.triangle diag k) :=
    (halfQuad_convex _ _ _).inter (halfQuad_convex _ _ _)
  intro z hz
  refine ⟨?_,cv.segment_subset hx.2 hy.2 hz⟩
  rcases split_segment (openSegment_subset_segment ℝ _ _ op) hz with h|h
  · rw [segment_symm] at h
    exact t.star_segment hx.1.1 h
  · exact t.star_segment hy.1.1 h

/-- At an extra vertex on a selected diagonal, the part of the diagonal
    in the vertex star is the segment joining the two neighboring vertices. -/
theorem star_diagonal (hv : v ∈ t.Extra) {f : Fin F}
    (hd : v ∈ baseDiagonal (Q.quad f) (diag f)) :
    ∃ x y, x ≠ y ∧ t.rim v ∩ baseDiagonal (Q.quad f) (diag f) = {x,y} ∧
      v ∈ openSegment ℝ x y ∧ t.star v ∩ baseDiagonal (Q.quad f) (diag f) = segment ℝ x y := by
  have eq : Q.triangle diag (f,false) ∩ Q.triangle diag (f,true) =
      baseDiagonal (Q.quad f) (diag f) := halfQuad_inter _ _ false
  rw [← eq] at hd ⊢
  exact t.seam_trace hv hd.1 hd.2 (by simp)

/-- The same interval description holds on a prescribed original edge,
    regardless of the diagonals on its two incident quadrilaterals. -/
theorem star_edge (hv : v ∈ t.Extra) {e : Fin q} (he : v ∈ Q.edge e) :
    ∃ x y, x ≠ y ∧ t.rim v ∩ Q.edge e = {x,y} ∧
      v ∈ openSegment ℝ x y ∧ t.star v ∩ Q.edge e = segment ℝ x y := by
  obtain ⟨f,g,ne,inc⟩ := Q.twice e
  have side (h : Fin F) (owner : h = f ∨ h = g) :
      v ∈ (Q.quad h).body ∧ ∃ a, v ∈ Q.triangle diag (h,a) := by
    obtain ⟨j,eq⟩ := (inc h).mpr owner
    rw [← eq,Q.face_edge_eq] at he
    have hit : v ∈ (Q.quad h).body := ((Q.quad h).sides j).1 he
    refine ⟨hit,?_⟩
    rw [← halfQuad_union _ (diag h)] at hit
    exact hit.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  obtain ⟨hf,a,ha⟩ := side f (Or.inl rfl)
  obtain ⟨hg,b,hb⟩ := side g (Or.inr rfl)
  have nov : ∀ i, (Q.quad f).v i ≠ v := by
    obtain ⟨_,_,_,_,h⟩ := hv
    exact h f
  obtain ⟨i,eq,hit⟩ := Q.contact_side ne hf hg nov
  rw [← Q.face_edge_open] at hit
  have edge : Q.face_edge f i = e := by
    by_contra diff
    exact Set.disjoint_left.mp (Q.edge_open_disjoint diff) hit he
  rw [← Q.face_edge_eq,edge] at eq
  have sub : Q.triangle diag (f,a) ∩ Q.triangle diag (g,b) ⊆ Q.edge e := by
    rw [← eq]
    exact Set.inter_subset_inter (halfQuad_subset _ _ _) (halfQuad_subset _ _ _)
  obtain ⟨x,y,xy,pair,op,trace⟩ := t.seam_trace hv ha hb
    (fun h => ne (congrArg Prod.fst h))
  have hx : x ∈ t.seamPoints v (f,a) (g,b) := by rw [pair]; exact Or.inl rfl
  have hy : y ∈ t.seamPoints v (f,a) (g,b) := by rw [pair]; exact Or.inr rfl
  have line : ∀ z ∈ t.rim v ∩ Q.edge e, ∃ c : ℝ, c • ((Q.edges e).2 - (Q.edges e).1) + v = z := by
    rintro z ⟨_,hz⟩
    rw [Grid.edge,segment_eq_image_lineMap] at he hz
    obtain ⟨s,_,hs⟩ := he
    obtain ⟨u,_,hu⟩ := hz
    refine ⟨u-s,?_⟩
    rw [← hs,← hu,AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',sub_smul,
      ← add_assoc,sub_add_cancel]
  have both := t.rim_line_pair inter_subset_left _ line ⟨hx.1,sub hx.2⟩ ⟨hy.1,sub hy.2⟩ xy
  refine ⟨x,y,xy,both,op,Set.Subset.antisymm ?_ ?_⟩
  · rintro z ⟨⟨u,vu,zu⟩,ze⟩
    have cv : Convex ℝ (Tet (t.vertices u) ∩ Q.edge e) :=
      (convex_convexHull ℝ _).inter (convex_segment _ _)
    have hz : z ∈ Tet (t.vertices u) ∩ Q.edge e := ⟨zu,ze⟩
    rw [PyramidFaces.generated_by_vertices cv (t.edge_trace u e)] at hz
    refine convexHull_min ?_ (convex_segment _ _) hz
    rintro w ⟨⟨c,hc⟩,wu,we⟩
    by_cases h : w = v
    · exact h.symm ▸ openSegment_subset_segment ℝ _ _ op
    have hw : w ∈ t.rim v ∩ Q.edge e := ⟨⟨⟨u,vu,wu⟩,⟨u,c,hc⟩,h⟩,we⟩
    rw [both] at hw
    exact (Set.insert_subset (left_mem_segment ℝ x y)
      (Set.singleton_subset_iff.mpr (right_mem_segment _ _ _))) hw
  · rw [← trace]
    exact Set.inter_subset_inter (Set.Subset.refl _) sub

#print axioms star_edge

#print axioms seam_subset_hull
#print axioms seam_pair
#print axioms seam_trace
#print axioms star_diagonal

end PolyHex.Prescribed.Refined
