import PlanarFan

/-!
# Radial intervals in a planar fan

The pieces of the rim may be repeated or lower dimensional. The exit
point in a given direction is unique even though its piece need not be.
The arguments work for any indexing type of base pieces.
-/

namespace PolyHex.Prescribed.PlanarFan
open Set Cubical
open Cone (ray)
noncomputable section

variable {I : Type} (P : PlanarFan I) {x y d : X} {r s : ℝ}

/-- A positive hit of a base bounds all other parameters in the solid. -/
theorem ray_le (hr : 0 < r) (hit : ∃ i, ray P.v d r ∈ P.B i)
    (hs : ray P.v d s ∈ P.S) : s ≤ r := by
  obtain ⟨i,hi⟩ := hit
  apply le_of_not_gt
  intro lt
  have pos := hr.trans lt
  apply P.last i _ hi _ hs
  rw [openSegment_eq_image']
  exact ⟨r/s,⟨div_pos hr pos,(div_lt_one pos).mpr lt⟩,
    by simp only [ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ pos.ne']⟩

/-- The intersection with the half-line is the full interval through the exit. -/
theorem ray_iff (hr : 0 < r) (hit : ∃ i, ray P.v d r ∈ P.B i)
    (hs : 0 ≤ s) : ray P.v d s ∈ P.S ↔ s ≤ r := by
  refine ⟨P.ray_le hr hit, ?_⟩
  intro le
  obtain ⟨i,hi⟩ := hit
  apply P.star _ (P.base_sub i hi)
  rw [segment_eq_image']
  exact ⟨s/r,⟨div_nonneg hs hr.le,(div_le_one hr).mpr le⟩,
    by simp only [ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hr.ne']⟩

theorem ray_unique (hr : 0 < r) (hit : ∃ i, ray P.v d r ∈ P.B i)
    (hs : 0 < s) (hit' : ∃ i, ray P.v d s ∈ P.B i) : r = s := by
  obtain ⟨i,hi⟩ := hit
  obtain ⟨j,hj⟩ := hit'
  exact le_antisymm (P.ray_le hs ⟨j,hj⟩ (P.base_sub i hi))
    (P.ray_le hr ⟨i,hi⟩ (P.base_sub j hj))

/-- For any direction realized at a positive parameter inside the fan,
    extend within a single cone until a base is reached. -/
theorem exit_of_hit (hd : d ≠ 0) (hs : 0 < s) (hx : ray P.v d s ∈ P.S) :
    ∃! r : ℝ, 0 < r ∧ ∃ i, ray P.v d r ∈ P.B i := by
  have ne : ray P.v d s ≠ P.v := by
    intro eq
    have h : s • d = 0 := add_left_cancel (eq.trans (add_zero P.v).symm)
    exact hd ((smul_eq_zero_iff_right hs.ne').mp h)
  obtain ⟨i,hi⟩ := (P.cover _).mp hx
  rw [← Cone.cone_hull _ (P.convex i)] at hi
  obtain ⟨t,ht,hit⟩ := (Cone.mem_cone ne).mp hi
  have pos := mul_pos (zero_lt_one.trans_le ht) hs
  have h : ∃ j, ray P.v d (t*s) ∈ P.B j := by
    refine ⟨i,?_⟩
    simpa only [ray,add_sub_cancel_left,smul_smul] using hit
  exact ⟨t*s,⟨pos,h⟩,fun _ h' => P.ray_unique h'.1 h'.2 pos h⟩

/-- The frame may extend beyond the fan. Its directions still enter the
    fan at positive parameters because of the relative neighborhood at v. -/
theorem ray_exit (hx : x ∈ Tri P.frame) (ne : x ≠ P.v) :
    ∃! r : ℝ, 0 < r ∧ ∃ i, ray P.v (x-P.v) r ∈ P.B i := by
  obtain ⟨U,op,hv,sub⟩ := P.around
  have open' := op.preimage (Cone.ray_continuous P.v (x-P.v))
  have zero : 0 ∈ ray P.v (x-P.v) ⁻¹' U := by simpa [ray] using hv
  obtain ⟨ε,pos,near⟩ := Metric.isOpen_iff.mp open' 0 zero
  obtain ⟨s,hs,small⟩ := exists_between (lt_min pos zero_lt_one)
  obtain ⟨bound,unit⟩ := lt_min_iff.mp small
  apply P.exit_of_hit (sub_ne_zero.mpr ne) hs
  refine sub ⟨near ?_,?_⟩
  · rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hs]
  · rw [Cone.ray_eq]
    exact (convex_convexHull ℝ _) P.member hx (sub_nonneg.mpr unit.le)
      hs.le (sub_add_cancel _ _)

theorem before_exit (hr : 0 < r) (hit : ∃ i, ray P.v (x-P.v) r ∈ P.B i) :
    x ∈ P.S ↔ 1 ≤ r := by
  simpa only [ray,one_smul,add_sub_cancel] using P.ray_iff hr hit zero_le_one

/-- Each point of the fan other than v is on a unique segment from v to
    the rim. The index of a base containing its endpoint need not be unique. -/
theorem tip (hx : x ∈ P.S) (ne : x ≠ P.v) :
    ∃! y, (∃ i, y ∈ P.B i) ∧ x ∈ segment ℝ P.v y := by
  obtain ⟨r,⟨hr,hit⟩,unique⟩ := P.ray_exit (P.planar hx) ne
  have le := (P.before_exit hr hit).mp hx
  refine ⟨ray P.v (x-P.v) r,⟨hit,?_⟩,?_⟩
  · rw [segment_eq_image']
    exact ⟨r⁻¹,⟨(inv_pos.mpr hr).le,(inv_le_one₀ hr).mpr le⟩,by
      simp only [ray,add_sub_cancel_left,inv_smul_smul₀ hr.ne',add_sub_cancel]⟩
  · rintro y ⟨hy,seg⟩
    rw [segment_eq_image'] at seg
    obtain ⟨s,⟨hs,_⟩,eq⟩ := seg
    have pos : 0 < s := lt_of_le_of_ne hs (by
      rintro rfl
      exact ne (by simpa only [zero_smul,add_zero] using eq.symm))
    have recov : ray P.v (x-P.v) s⁻¹ = y := by
      rw [← eq]
      simp only [ray,add_sub_cancel_left,inv_smul_smul₀ pos.ne',add_sub_cancel]
    have same := unique s⁻¹ ⟨inv_pos.mpr pos,by rw [recov]; exact hy⟩
    rw [← same,recov]

/-- Every frame direction has a unique geometric endpoint on the rim.
    The segment to it describes membership even beyond the fan. -/
theorem ray_segment (hx : x ∈ Tri P.frame) (ne : x ≠ P.v) :
    ∃! y, (∃ i, y ∈ P.B i) ∧ (∃ r : ℝ, 0 < r ∧ ray P.v (x-P.v) r = y) ∧
      (x ∈ P.S ↔ x ∈ segment ℝ P.v y) := by
  obtain ⟨r,⟨hr,hit⟩,unique⟩ := P.ray_exit hx ne
  refine ⟨ray P.v (x-P.v) r,⟨hit,⟨r,hr,rfl⟩,?_⟩,?_⟩
  · constructor
    · intro h
      have le := (P.before_exit hr hit).mp h
      rw [segment_eq_image']
      exact ⟨r⁻¹,⟨(inv_pos.mpr hr).le,(inv_le_one₀ hr).mpr le⟩,by
        simp only [ray,add_sub_cancel_left,inv_smul_smul₀ hr.ne',add_sub_cancel]⟩
    · obtain ⟨i,hi⟩ := hit
      exact fun h => P.star _ (P.base_sub i hi) h
  · rintro _ ⟨hy,⟨s,hs,rfl⟩,_⟩
    rw [unique s ⟨hs,hy⟩]

/-- The two closed cones meet along exactly the cone on the common base.
    Disjoint bases give just the singleton apex. -/
theorem cone_inter (i j : I) :
    convexHull ℝ (insert P.v (P.B i)) ∩ convexHull ℝ (insert P.v (P.B j)) =
      convexHull ℝ (insert P.v (P.B i ∩ P.B j)) := by
  rw [← Cone.cone_hull _ (P.convex i),← Cone.cone_hull _ (P.convex j),
      ← Cone.cone_hull _ ((P.convex i).inter (P.convex j))]
  refine Subset.antisymm ?_ (subset_inter (Cone.cone_mono inter_subset_left)
    (Cone.cone_mono inter_subset_right))
  rintro x ⟨hi,hj⟩
  by_cases e : x = P.v
  · exact e.symm ▸ Cone.apex _ _
  obtain ⟨r,hr,ri⟩ := (Cone.mem_cone e).mp hi
  obtain ⟨s,hs,sj⟩ := (Cone.mem_cone e).mp hj
  have eq := P.ray_unique (zero_lt_one.trans_le hr) ⟨i,ri⟩
    (zero_lt_one.trans_le hs) ⟨j,sj⟩
  exact (Cone.mem_cone e).mpr ⟨r,hr,ri,eq.symm ▸ sj⟩

#print axioms ray_segment
#print axioms cone_inter

private theorem crossing :
    ∃ x ∈ Tri P.frame, ∃ y ∈ Tri P.frame,
      x ≠ P.v ∧ y ≠ P.v ∧ P.v ∈ openSegment ℝ x y := by
  by_contra no
  apply P.not_corner
  refine extremePoints_convexHull_subset (𝕜 := ℝ) (mem_extremePoints.mpr ⟨P.member,?_⟩)
  intro x hx y hy seg
  by_cases ex : x = P.v
  · subst x
    exact ⟨rfl,(left_mem_openSegment_iff.mp seg).symm⟩
  by_cases ey : y = P.v
  · subst y
    exact ⟨right_mem_openSegment_iff.mp seg,rfl⟩
  exact (no ⟨x,hx,y,hy,ex,ey,seg⟩).elim

/-- Rescaling the two opposite directions by arbitrary positive factors
    preserves strict betweenness. -/
private theorem scale_crossing {z : X} (h : z ∈ openSegment ℝ x y)
    (hr : 0 < r) (hs : 0 < s) :
    z ∈ openSegment ℝ (ray z (x-z) r) (ray z (y-z) s) := by
  obtain ⟨a,b,ha,hb,mass,eq⟩ := h
  have zero : a • (x-z) + b • (y-z) = 0 := by
    rw [smul_sub,smul_sub,sub_add_sub_comm,eq,← add_smul,mass,one_smul,sub_self]
  have weighted : (a/r) • ray z (x-z) r + (b/s) • ray z (y-z) s =
      (a/r+b/s) • z := by
    rw [ray,ray,smul_add,smul_add,smul_smul,smul_smul,div_mul_cancel₀ _ hr.ne',
      div_mul_cancel₀ _ hs.ne',add_add_add_comm,zero,add_zero,add_smul]
  have hp := div_pos ha hr
  have hq := div_pos hb hs
  have pos := add_pos hp hq
  refine ⟨(a/r)/(a/r+b/s),(b/s)/(a/r+b/s),div_pos hp pos,div_pos hq pos,?_,?_⟩
  · rw [← add_div,div_self pos.ne']
  · rw [div_eq_inv_mul (a/r),div_eq_inv_mul (b/s),mul_smul,mul_smul,← smul_add,
      weighted,inv_smul_smul₀ pos.ne']

/-- The missing vertex is not a corner of the frame, so some complete
    line through it meets the rim on both sides. -/
theorem opposite_exits :
    ∃ x y, (∃ i, x ∈ P.B i) ∧ (∃ j, y ∈ P.B j) ∧ P.v ∈ openSegment ℝ x y := by
  obtain ⟨x,hx,y,hy,nx,ny,seg⟩ := P.crossing
  obtain ⟨r,⟨hr,rx⟩,_⟩ := P.ray_exit hx nx
  obtain ⟨s,⟨hs,sy⟩,_⟩ := P.ray_exit hy ny
  exact ⟨_,_,rx,sy,scale_crossing seg hr hs⟩

theorem base_hull (i : I) : P.B i ⊆ convexHull ℝ P.R := by
  rw [P.bases i]
  exact convexHull_mono inter_subset_left

theorem apex_hull : P.v ∈ convexHull ℝ P.R := by
  obtain ⟨x,y,⟨i,hi⟩,⟨j,hj⟩,seg⟩ := P.opposite_exits
  exact (convex_convexHull ℝ _).openSegment_subset (P.base_hull i hi) (P.base_hull j hj) seg

theorem hull_sub : P.S ⊆ convexHull ℝ P.R := by
  intro x hx
  obtain ⟨i,hi⟩ := (P.cover x).mp hx
  exact convexHull_min (insert_subset_iff.mpr ⟨P.apex_hull,P.base_hull i⟩)
    (convex_convexHull ℝ _) hi

#print axioms ray_le
#print axioms ray_iff
#print axioms ray_unique
#print axioms exit_of_hit
#print axioms ray_exit
#print axioms before_exit
#print axioms tip
#print axioms opposite_exits
#print axioms base_hull
#print axioms apex_hull
#print axioms hull_sub

end
end PolyHex.Prescribed.PlanarFan
