import Residue
import FacetGeometry
import ConeSimplex
import Mathlib.Analysis.Convex.Exposed
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# The six closed facets cover the boundary of a solid hexahedron

At each boundary point a supporting linear functional exposes a
nonempty proper face. If only one facet contains a point, a small
ball meets no other facet. Inside this ball, a segment from a point
of the facet plane to an interior point crosses the plane only at
its first endpoint. This puts a relative neighborhood in the facet.
-/
namespace PolyHex.Prescribed.SolidHex
open Set Cubical

variable (c : SolidHex) {x : X}

theorem face_frontier (f : Fin 6) : (c.face f).body ⊆ frontier c.cell.body := by
  have h := (c.facet f).1
  exact fun _ hx => ⟨subset_closure (c.face_sub f hx),
    fun hi => h.2.1 (FacetGeometry.extreme_interior h.2.2.2 hi hx)⟩

theorem frontier_cover (hx : x ∈ frontier c.cell.body) :
    ∃ f, x ∈ (c.face f).body := by
  have xc := c.cell.closed.frontier_subset hx
  obtain ⟨L,hL⟩ := geometric_hahn_banach_open_point c.cell.convex.interior isOpen_interior hx.2
  have weak : c.cell.body ⊆ {z | L z ≤ L x} :=
    (Residue.regular_convex c.cell.closed c.cell.convex c.full).symm.subset.trans
      (closure_minimal (fun z hz => (hL z hz).le)
        (isClosed_le L.continuous continuous_const))
  have ex : IsExposed ℝ c.cell.body (L.toExposed c.cell.body) :=
    ContinuousLinearMap.toExposed.isExposed
  have hit : x ∈ L.toExposed c.cell.body := ⟨xc,fun _ h => weak h⟩
  have ne : L.toExposed c.cell.body ≠ c.cell.body := by
    intro eq
    obtain ⟨y,hy⟩ := c.full
    have ym := eq.symm.subset (interior_subset hy)
    exact (hL y hy).not_le (ym.2 x xc)
  obtain ⟨S,fac,sub⟩ := FacetGeometry.larger_facet c.cell
    ⟨⟨x,hit⟩,ne,ex.convex c.cell.convex,ex.isExtreme⟩
  obtain ⟨f,rfl⟩ := (c.listed S).mp fac
  exact ⟨f,sub hit⟩

theorem frontier_eq : frontier c.cell.body = ⋃ f, (c.face f).body :=
  Subset.antisymm (fun _ hx => mem_iUnion.mpr (c.frontier_cover hx))
    (iUnion_subset c.face_frontier)

/-- Intersecting the body with the affine span of a facet recovers that facet. -/
theorem on_face (f : Fin 6) (h : x ∈ affineSpan ℝ (c.face f).body)
    (hx : x ∈ c.cell.body) : x ∈ (c.face f).body := by
  have sp : x ∈ affineSpan ℝ (range (Subtype.val : (c.face f).body → X)) := by
    rwa [Subtype.range_coe]
  obtain ⟨y,hy,r,hr,hit⟩ := ConeSimplex.span_witness sp
  rw [Subtype.range_coe,(c.facet f).1.2.2.1.convexHull_eq] at hy hit
  exact ((c.facet f).1.2.2.2.2 hx (c.face_sub f hy) hit
    ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩).1

private theorem leaves_plane {S : Set X} {y z w : X}
    (hy : y ∈ affineSpan ℝ S) (hz : z ∉ affineSpan ℝ S)
    (seg : w ∈ segment ℝ y z) (hw : w ∈ S) : w = y := by
  rw [segment_eq_image_lineMap] at seg
  obtain ⟨t,_,rfl⟩ := seg
  by_cases eq : t = 0
  · rw [eq,AffineMap.lineMap_apply_zero]
  have h := AffineMap.lineMap_mem t⁻¹ hy (subset_affineSpan ℝ S hw)
  rw [AffineMap.lineMap_apply_module',AffineMap.lineMap_apply_module',
    add_sub_cancel_right,smul_smul,inv_mul_cancel₀ eq,one_smul,sub_add_cancel] at h
  exact (hz h).elim

/-- A small ball avoiding all other facets contains the corresponding
    relative ball in this facet. -/
theorem relative_of_unique (f : Fin 6) (hx : x ∈ (c.face f).body)
    (unique : ∀ g, x ∈ (c.face g).body → g = f) :
    x ∈ Assembly.relativeInterior (c.face f).body := by
  let D := ⋃ g : {g : Fin 6 // g ≠ f}, (c.face g.val).body
  have closed : IsClosed D := isClosed_iUnion_of_finite
    (fun g => (finite_range (c.face g.val).v).isClosed_convexHull)
  have off : x ∈ Dᶜ := by
    intro hit
    obtain ⟨g,hg⟩ := mem_iUnion.mp hit
    exact g.property (unique _ hg)
  obtain ⟨r,hr,avoid⟩ := Metric.isOpen_iff.mp closed.isOpen_compl x off
  have localFace {w} (hw : w ∈ Metric.ball x r) (hf : w ∈ frontier c.cell.body) :
      w ∈ (c.face f).body := by
    obtain ⟨g,hg⟩ := c.frontier_cover hf
    by_cases eq : g = f
    · exact eq ▸ hg
    exact (avoid hw (mem_iUnion.mpr ⟨⟨g,eq⟩,hg⟩)).elim
  have dense := (Residue.regular_convex c.cell.closed c.cell.convex c.full).symm.subset
    (c.face_sub f hx)
  obtain ⟨z,hz,inside⟩ := mem_closure_iff.mp dense _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  have outside : z ∉ affineSpan ℝ (c.face f).body :=
    fun h => (c.face_frontier f (c.on_face f h (interior_subset inside))).2 inside
  let v : affineSpan ℝ (c.face f).body → X := Subtype.val
  have sub : v ⁻¹' Metric.ball x r ⊆ v ⁻¹' (c.face f).body := by
    intro t ht
    change v t ∈ (c.face f).body
    apply c.on_face f t.property
    by_contra out
    have span : segment ℝ (v t) z ⊆ Metric.ball x r := (convex_ball x r).segment_subset ht hz
    have avoidFront : segment ℝ (v t) z ⊆ interior c.cell.body ∪ c.cell.bodyᶜ := by
      intro w hw
      by_cases member : w ∈ c.cell.body
      · left
        by_contra missing
        have hf := localFace (span hw) ⟨subset_closure member,missing⟩
        exact out ((leaves_plane t.property outside hw hf) ▸ member)
      exact Or.inr member
    have allInside := IsPreconnected.subset_left_of_subset_union isOpen_interior
      c.cell.closed.isOpen_compl (disjoint_left.mpr (fun _ h n => n (interior_subset h)))
      avoidFront ⟨z,right_mem_segment ℝ _ _,inside⟩ (convex_segment _ _).isPreconnected
    exact out (interior_subset (allInside (left_mem_segment ℝ _ _)))
  refine ⟨⟨x,subset_affineSpan ℝ _ hx⟩,?_,rfl⟩
  exact interior_maximal sub (Metric.isOpen_ball.preimage continuous_subtype_val)
    (Metric.mem_ball_self hr)

theorem other_face (f : Fin 6) (hx : x ∈ (c.face f).body)
    (miss : x ∉ Assembly.relativeInterior (c.face f).body) :
    ∃ g, g ≠ f ∧ x ∈ (c.face g).body := by
  by_contra no
  exact miss (c.relative_of_unique f hx (fun g hg => by_contra (fun ne => no ⟨g,ne,hg⟩)))

theorem relative_iff_unique (f : Fin 6) (hx : x ∈ (c.face f).body) :
    x ∈ Assembly.relativeInterior (c.face f).body ↔
      ∀ g, x ∈ (c.face g).body → g = f := by
  refine ⟨?_,c.relative_of_unique f hx⟩
  intro hi g hg
  have sub : (c.face f).body ⊆ (c.face g).body := by
    intro y hy
    rcases (Assembly.relative_radial hi).extend y hy with eq|⟨z,hz,seg⟩
    · exact eq ▸ hg
    exact ((c.facet g).1.2.2.2.2 (c.face_sub f hy) (c.face_sub f hz) hg seg).1
  exact (c.distinct ((c.facet f).2 _ (c.facet g).1 sub)).symm

/-- With disjoint terminal faces in slots 4 and 5, a boundary point
    outside their relative interiors must be on one of the four sides. -/
theorem side_cover (dis : Disjoint (c.face 4).body (c.face 5).body)
    (hx : x ∈ frontier c.cell.body)
    (a : x ∉ Assembly.relativeInterior (c.face 4).body)
    (b : x ∉ Assembly.relativeInterior (c.face 5).body) :
    ∃ f : Fin 6, f.val < 4 ∧ x ∈ (c.face f).body := by
  obtain ⟨f,hf⟩ := c.frontier_cover hx
  by_cases h4 : f = 4
  · subst f
    obtain ⟨g,ne,hg⟩ := c.other_face 4 hf a
    have ng : g ≠ 5 := by
      rintro rfl
      exact disjoint_left.mp dis hf hg
    exact ⟨g,by omega,hg⟩
  by_cases h5 : f = 5
  · subst f
    obtain ⟨g,ne,hg⟩ := c.other_face 5 hf b
    have ng : g ≠ 4 := by
      rintro rfl
      exact disjoint_left.mp dis hg hf
    exact ⟨g,by omega,hg⟩
  exact ⟨f,by omega,hf⟩

#print axioms face_frontier
#print axioms frontier_cover
#print axioms frontier_eq
#print axioms on_face
#print axioms relative_of_unique
#print axioms other_face
#print axioms relative_iff_unique
#print axioms side_cover

end PolyHex.Prescribed.SolidHex
