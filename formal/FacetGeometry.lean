import WedgeData
import ExactSkin
import PyramidFaces

/-!
# From closed geometric contacts to incidence at a facet

Only finite hulls, full dimension and face-to-face contacts are needed here.
No multiplicity table is used.
-/

namespace PolyHex.FacetGeometry
open Prescribed Cubical Set

variable {C S : Set X} {z : X}

theorem near_point {U : Set X} (o : IsOpen U) (a : z ∈ U) (y : X) :
    ∃ p ∈ U, p ∈ openSegment ℝ z y := by
  have cont : Continuous (fun t : ℝ => AffineMap.lineMap z y t) := by
    simp only [AffineMap.lineMap_apply_module']
    exact (continuous_id.smul continuous_const).add continuous_const
  have at0 : (0:ℝ) ∈ (fun t : ℝ => AffineMap.lineMap z y t) ⁻¹' U := by
    simpa only [mem_preimage,AffineMap.lineMap_apply_zero] using a
  obtain ⟨l,r,⟨hl,hr⟩,sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((o.preimage cont).mem_nhds at0)
  obtain ⟨t,ht,u⟩ := exists_between (lt_min hr zero_lt_one)
  rw [openSegment_eq_image_lineMap]
  exact ⟨_,sub ⟨hl.trans ht,u.trans_le (min_le_left _ _)⟩,
    t,⟨ht,u.trans_le (min_le_right _ _)⟩,rfl⟩

theorem extreme_interior (e : IsExtreme ℝ C S) (h : z ∈ interior C) (s : z ∈ S) : S = C := by
  refine Subset.antisymm e.1 ?_
  intro x hx
  let l := fun t : ℝ => AffineMap.lineMap x z t
  have cont : Continuous l := by
    simp only [l,AffineMap.lineMap_apply_module']
    exact (continuous_id.smul continuous_const).add continuous_const
  have at1 : (1:ℝ) ∈ l ⁻¹' interior C := by
    simpa only [mem_preimage,l,AffineMap.lineMap_apply_one] using h
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage cont).mem_nhds at1)
  obtain ⟨t,u,v⟩ := exists_between hb
  have pos := zero_lt_one.trans u
  have inside : l t ∈ C := interior_subset (sub ⟨ha.trans u,v⟩)
  refine (e.2 hx inside s ?_).1
  rw [openSegment_eq_image_lineMap]
  refine ⟨t⁻¹,⟨inv_pos.mpr pos,inv_lt_one_of_one_lt₀ u⟩,?_⟩
  rw [AffineMap.lineMap_apply_module',show l t = _ from AffineMap.lineMap_apply_module' x z t,
    add_sub_cancel_right,smul_smul,inv_mul_cancel₀ pos.ne',one_smul,sub_add_cancel]

theorem larger_facet (c : HexCell) (h : ProperFace c.body S) :
    ∃ F, Facet c.body F ∧ S ⊆ F := by
  let A := {T : Set X | ProperFace c.body T ∧ S ⊆ T}
  have finite : A.Finite := by
    refine ((finite_range c.corner).finite_subsets.image (convexHull ℝ)).subset ?_
    intro T hT
    have ex := hT.1.2.2.2
    rw [c.hull] at ex
    exact ⟨range c.corner ∩ T,inter_subset_left,
      (PyramidFaces.generated_by_vertices hT.1.2.2.1 ex).symm⟩
  obtain ⟨F,hF,hi⟩ := finite.exists_maximal_wrt id A ⟨S,h,Subset.rfl⟩
  exact ⟨F,⟨hF.1,fun T hT sub => hi T ⟨hT,hF.2.trans sub⟩ sub⟩,hF.2⟩

structure Regular {ι : Type} {K : Set X} (m : Mesh K ι) : Prop where
  full : ∀ i, (interior (m.cell i).body).Nonempty
  distinct : Function.Injective (fun i => (m.cell i).body)

variable {ι : Type} {K : Set X} {m : Mesh K ι} (r : Regular m)

include r in
theorem interior_private {i j} (hz : z ∈ interior (m.cell i).body)
    (hit : z ∈ (m.cell j).body) : i = j := by
  have eq := extreme_interior (m.meet i j) hz ⟨interior_subset hz,hit⟩
  have sub : (m.cell i).body ⊆ (m.cell j).body := eq.symm.subset.trans inter_subset_right
  have e : IsExtreme ℝ (m.cell j).body (m.cell i).body := by
    simpa only [inter_eq_self_of_subset_right sub] using m.meet j i
  obtain ⟨x,hx⟩ := r.full i
  exact r.distinct (extreme_interior e (interior_mono sub hx) (interior_subset hx))

include r in
theorem proper_hit {g : Quad} {i} (h : Facet (m.cell i).body g.body) {j}
    (hj : g.body ⊆ (m.cell j).body) : ProperFace (m.cell j).body g.body := by
  refine ⟨h.1.1,?_,g.convex,m.transfer h.1.2.2.2 hj⟩
  intro he
  obtain ⟨x,hx⟩ := r.full j
  have eq := interior_private r hx (h.1.2.2.2.1 (he.symm ▸ interior_subset hx))
  subst j
  exact h.1.2.1 he

theorem center_hit {g : Quad} {i} (h : Facet (m.cell i).body g.body)
    (d₀ : z ∈ openSegment ℝ (g.v 0) (g.v 2)) (d₁ : z ∈ openSegment ℝ (g.v 1) (g.v 3))
    {j} (hj : z ∈ (m.cell j).body) : g.body ⊆ (m.cell j).body := by
  have gz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 d₀
  have ex : IsExtreme ℝ g.body (g.body ∩ (m.cell j).body) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy w hw seg
    have a := h.1.2.2.2.1
    obtain ⟨p,q⟩ := (m.meet i j).2 (a hx) (a hy) ⟨a hw.1,hw.2⟩ seg
    exact ⟨⟨hx,p.2⟩,hy,q.2⟩
  exact (g.center_forces ex (g.convex.inter (m.cell j).convex) ⟨gz,hj⟩ d₀ d₁).trans
    inter_subset_right

/-- If a point in the solid's interior is on a proper face, at least one
    other cell covers it. Finiteness lets us exclude all cells missing it. -/
theorem second_cell [Finite ι] {i} (h : ProperFace (m.cell i).body S)
    (hz : z ∈ S) (inside : z ∈ interior K) : ∃ j, j ≠ i ∧ z ∈ (m.cell j).body := by
  by_contra no
  let A := ⋃ j : {j // j ≠ i}, (m.cell j.val).body
  have cl : IsClosed A := isClosed_iUnion_of_finite fun j => (m.cell j.val).closed
  have miss : z ∈ Aᶜ := by
    intro u
    obtain ⟨j,hj⟩ := mem_iUnion.mp u
    exact no ⟨j.val,j.property,hj⟩
  have sub : interior K ∩ Aᶜ ⊆ (m.cell i).body := by
    rintro x ⟨hx,xmiss⟩
    obtain ⟨j,hj⟩ := (m.cover x).mp (interior_subset hx)
    by_cases e : j = i
    · exact e ▸ hj
    · exact (xmiss (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)).elim
  have inner := interior_maximal sub (isOpen_interior.inter cl.isOpen_compl)
  exact h.2.1 (extreme_interior h.2.2.2 (inner ⟨inside,miss⟩) hz)

#print axioms near_point
#print axioms extreme_interior
#print axioms larger_facet
#print axioms interior_private
#print axioms proper_hit
#print axioms center_hit
#print axioms second_cell

end PolyHex.FacetGeometry
