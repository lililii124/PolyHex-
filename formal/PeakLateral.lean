import PeakFaces

/-!
# Lateral faces of a quadrilateral pyramid

The height of a point determines its radial parameter. Projecting an
open chord to the base expresses its projection as a weighted average
of the projected endpoints, omitting any endpoint equal to the apex.
This also treats a cone over the empty set.
-/
namespace PolyHex.Prescribed.Quad
open Cubical Set

variable (g : Quad) {z : X} {E : Set X}

private theorem peak_parameter {x : X} (hx : x ∈ peak z g.body) :
    ∃ u ∈ g.body, ∃ r ∈ Icc (0:ℝ) 1, z + r • (u-z) = x := by
  unfold peak at hx
  rw [← Cone.cone_hull z g.convex] at hx
  rcases hx with e|h
  · exact ⟨_,(g.corners 0).1,0,⟨le_rfl,zero_le_one⟩,by rw [e,zero_smul,add_zero]⟩
  obtain ⟨u,hu,seg⟩ := mem_iUnion₂.mp h
  rw [segment_eq_image'] at seg
  exact ⟨u,hu,seg⟩

theorem peak_project (full : (interior (peak z g.body)).Nonempty) (cv : Convex ℝ E)
    (sub : E ⊆ g.body) {u : X} (hu : u ∈ g.body) {r : ℝ} (hr : 0 < r)
    (hit : z + r • (u-z) ∈ peak z E) : u ∈ E := by
  obtain ⟨L,d,pos,flat⟩ := g.peak_height full
  have ne : d - L z ≠ 0 := (sub_neg.mpr pos).ne
  unfold peak at hit
  rw [← Cone.cone_hull z cv] at hit
  rcases hit with e|h
  · have atZ := congrArg L e
    rw [map_add,map_smul,map_sub,flat u hu,smul_eq_mul] at atZ
    exact (mul_ne_zero hr.ne' ne (by linarith only [atZ])).elim
  obtain ⟨w,hw,line⟩ := mem_iUnion₂.mp h
  rw [segment_eq_image'] at line
  obtain ⟨s,_,e⟩ := line
  have same : r • (u-z) = s • (w-z) := add_left_cancel e.symm
  have both := congrArg L same
  rw [map_smul,map_smul,map_sub,map_sub,flat u hu,flat w (sub hw),smul_eq_mul,smul_eq_mul] at both
  have eq := mul_right_cancel₀ ne both
  rw [← eq] at same
  have first : u-z = w-z := by
    have h := congrArg (fun x : X => r⁻¹ • x) same
    simpa only [inv_smul_smul₀ hr.ne'] using h
  have uw : u = w := by
    simpa only [sub_add_cancel] using congrArg (fun x : X => x + z) first
  exact uw.symm ▸ hw

private theorem peak_endpoint (full : (interior (peak z g.body)).Nonempty)
    (cv : Convex ℝ E) (ex : IsExtreme ℝ g.body E)
    {x y p : X} (hx : x ∈ peak z g.body) (hy : y ∈ peak z g.body)
    (hp : p ∈ peak z E) (seg : p ∈ openSegment ℝ x y) : x ∈ peak z E := by
  obtain ⟨u,hu,r,hr,rfl⟩ := g.peak_parameter hx
  obtain ⟨w,hw,s,hs,rfl⟩ := g.peak_parameter hy
  obtain ⟨a,b,ha,hb,mass,rfl⟩ := seg
  rcases hr.1.eq_or_lt with h|pos
  · rw [← h,zero_smul,add_zero]
    exact subset_convexHull ℝ _ (mem_insert _ _)
  let t := a*r + b*s
  have ht : 0 < t := add_pos_of_pos_of_nonneg (mul_pos ha pos) (mul_nonneg hb.le hs.1)
  have sum : a*r/t + b*s/t = 1 := by rw [← add_div]; exact div_self ht.ne'
  let q := (a*r/t) • u + (b*s/t) • w
  have base : q ∈ g.body := g.convex hu hw (div_pos (mul_pos ha pos) ht).le
    (div_nonneg (mul_nonneg hb.le hs.1) ht.le) sum
  have eq : z + t • (q-z) = a • (z + r • (u-z)) + b • (z + s • (w-z)) := by
    unfold q
    rw [smul_sub,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ ht.ne',mul_div_cancel₀ _ ht.ne']
    funext i
    simp only [t,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [congrArg (fun c : ℝ => c * z i) mass]
  have projected : q ∈ E := g.peak_project full cv ex.1 base ht (eq.symm ▸ hp)
  have first : u ∈ E := by
    rcases hs.1.eq_or_lt with h|p
    · have same : q = u := by
        simp only [q,t,← h,mul_zero,add_zero,div_self (mul_pos ha pos).ne',
          one_smul,zero_div,zero_smul]
      exact same ▸ projected
    · exact (ex.2 hu hw projected ⟨_,_,div_pos (mul_pos ha pos) ht,
        div_pos (mul_pos hb p) ht,sum,rfl⟩).1
  unfold peak
  rw [← Cone.cone_hull z cv]
  exact Or.inr (mem_iUnion₂.mpr ⟨u,first,by rw [segment_eq_image']; exact ⟨r,hr,rfl⟩⟩)

theorem peak_lateral (full : (interior (peak z g.body)).Nonempty)
    (cv : Convex ℝ E) (ex : IsExtreme ℝ g.body E) :
    IsExtreme ℝ (peak z g.body) (peak z E) := by
  refine ⟨convexHull_mono (insert_subset_insert ex.1),?_⟩
  intro x hx y hy p hp seg
  exact ⟨g.peak_endpoint full cv ex hx hy hp seg,
    g.peak_endpoint full cv ex hy hx hp (by rw [openSegment_symm]; exact seg)⟩

#print axioms peak_project
#print axioms peak_lateral

end PolyHex.Prescribed.Quad
