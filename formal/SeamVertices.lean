import Rim
import IncidentQuad

namespace PolyHex.Prescribed.Refined
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T) {v x y z : X}

/-- A vertex on a segment from the center to a rim vertex must be an
    endpoint. Transfer the vertex to a tetrahedron containing that segment. -/
theorem rim_no_middle (hx : x ∈ t.rim v) (hy : y ∈ t.rim v)
    (hit : x ∈ segment ℝ v y) : x = y := by
  obtain ⟨i,hi,hiy⟩ := hy.1
  obtain ⟨j,k,eq⟩ := hx.2.1
  have hix : x ∈ Tet (t.vertices i) := (convex_convexHull ℝ _).segment_subset hi hiy hit
  have old : x ∈ range (t.vertices i) := t.transfer_vertex (j := j) ⟨k,eq⟩ i hix
  have ex := PyramidFaces.subset_extreme (t.independent i) (singleton_subset_iff.mpr old)
  rw [convexHull_singleton] at ex
  have ends := (mem_extremePoints_iff_forall_segment.mp (isExtreme_singleton.mp ex)).2
    _ hi _ hiy hit
  exact (ends.resolve_left hx.2.2.symm).symm

theorem rim_same_ray (hx : x ∈ t.rim v) (hy : y ∈ t.rim v) {d : X} {a b : ℝ}
    (ha : a • d + v = x) (hb : b • d + v = y)
    (same : 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0) : x = y := by
  have either : Wbtw ℝ v x y ∨ Wbtw ℝ v y x := by
    rw [← ha,← hb]
    rcases same with h|h
    · exact wbtw_or_wbtw_smul_vadd_of_nonneg v d h.1 h.2
    · exact wbtw_or_wbtw_smul_vadd_of_nonpos v d h.1 h.2
  rcases either with h|h
  · exact t.rim_no_middle hx hy h.mem_segment
  · exact (t.rim_no_middle hy hx h.mem_segment).symm

theorem rim_line_pair {s : Set X} (sub : s ⊆ t.rim v) (d : X)
    (line : ∀ x ∈ s, ∃ a : ℝ, a • d + v = x)
    (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) : s = {x,y} := by
  refine Set.Subset.antisymm ?_ (Set.insert_subset hx (Set.singleton_subset_iff.mpr hy))
  intro z hz
  obtain ⟨a,ha⟩ := line x hx
  obtain ⟨b,hb⟩ := line y hy
  obtain ⟨c,hc⟩ := line z hz
  have xy := mt (t.rim_same_ray (sub hx) (sub hy) ha hb) ne
  have zx := t.rim_same_ray (sub hz) (sub hx) hc ha
  have zy := t.rim_same_ray (sub hz) (sub hy) hc hb
  change z = x ∨ z = y
  rcases le_total 0 a with a₀|a₀
  · have b₀ : b ≤ 0 := le_of_not_ge (fun ge => xy (Or.inl ⟨a₀,ge⟩))
    exact (le_total 0 c).imp (fun ge => zx (Or.inl ⟨ge,a₀⟩)) (fun le => zy (Or.inr ⟨le,b₀⟩))
  · have b₀ : 0 ≤ b := le_of_not_ge (fun le => xy (Or.inr ⟨a₀,le⟩))
    exact (le_total c 0).imp (fun le => zx (Or.inr ⟨le,a₀⟩)) (fun ge => zy (Or.inl ⟨ge,b₀⟩))

theorem rim_line_independent {s : Set X} (sub : s ⊆ t.rim v) (d : X)
    (line : ∀ x ∈ s, ∃ a : ℝ, a • d + v = x) :
    AffineIndependent ℝ (fun x : ↥s => x.val) := by
  by_cases one : s.Subsingleton
  · letI : Subsingleton ↥s := ⟨fun a b => Subtype.ext (one a.property b.property)⟩
    exact affineIndependent_of_subsingleton _ _
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp one
  apply (affineIndependent_of_ne ℝ ne).range.mono
  rw [t.rim_line_pair sub d line hx hy ne]
  rintro _ (rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem seam_on_line (hv : v ∈ t.Extra) {j k : Fin F × Bool}
    (hj : v ∈ Q.triangle diag j) (hk : v ∈ Q.triangle diag k) (ne : j ≠ k) :
    ∃ d : X, d ≠ 0 ∧ ∀ x ∈ t.seamPoints v j k, ∃ a : ℝ, a • d + v = x := by
  obtain ⟨p,r,diff,eq,op,_⟩ := t.seam_segment hv hj hk ne
  refine ⟨r-p,sub_ne_zero.mpr diff.symm,?_⟩
  have mid := openSegment_subset_segment ℝ _ _ op
  intro x hx
  have inSeg := eq ▸ hx.2
  rw [segment_eq_image_lineMap] at mid inSeg
  obtain ⟨a,_,ha⟩ := mid
  obtain ⟨b,_,hb⟩ := inSeg
  refine ⟨b-a,?_⟩
  rw [← ha,← hb,AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',sub_smul,
    ← add_assoc,sub_add_cancel]

/-- On the intersection of two prescribed triangles through an extra
    vertex there is at most one old rim vertex in either direction. -/
theorem seam_independent (hv : v ∈ t.Extra) {j k : Fin F × Bool}
    (hj : v ∈ Q.triangle diag j) (hk : v ∈ Q.triangle diag k) (ne : j ≠ k) :
    AffineIndependent ℝ (fun x : ↥(t.seamPoints v j k) => x.val) := by
  obtain ⟨d,_,line⟩ := t.seam_on_line hv hj hk ne
  exact t.rim_line_independent inter_subset_left d line

#print axioms rim_no_middle
#print axioms rim_same_ray
#print axioms rim_line_pair
#print axioms rim_line_independent
#print axioms seam_on_line
#print axioms seam_independent

end PolyHex.Prescribed.Refined
