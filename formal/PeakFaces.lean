import PeakIntersection
import FoldPlanes
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# The base facet and contacts of the merged quadrilateral pyramids

Full dimension forces the apex off the base plane. The extremality
proof takes place in the whole convex pyramid, so the diagonal used
during construction has no role in its final face lattice.
-/

namespace PolyHex.Prescribed
open Cubical Set

namespace Quad
variable (g : Quad) {z : X}

/-- A supporting plane with positive height at the apex. -/
theorem peak_height (full : (interior (peak z g.body)).Nonempty) :
    ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ), d < L z ∧ ∀ x ∈ g.body, L x = d := by
  obtain ⟨L,nz,onPlane⟩ := g.plane (g.corners 0).1
  have diff : L z ≠ L (g.v 0) := by
    intro eq
    obtain ⟨x,hx,ne⟩ := FacetGeometry.off_plane isOpen_interior full nz (g.v 0)
    have generators : insert z g.body ⊆ {y | L y = L (g.v 0)} :=
      insert_subset eq (fun y hy => onPlane y hy)
    have h : L x = L (g.v 0) :=
      convexHull_min generators (convex_hyperplane L.isLinear _) (interior_subset hx)
    exact ne ((map_sub L _ _).trans (sub_eq_zero.mpr h))
  rcases lt_or_gt_of_ne diff with h|h
  · exact ⟨-L,-L (g.v 0),neg_lt_neg h,fun x hx => congrArg Neg.neg (onPlane x hx)⟩
  · exact ⟨L,_,h,onPlane⟩

theorem peak_level (full : (interior (peak z g.body)).Nonempty) :
    ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ), d < L z ∧ (∀ x ∈ g.body, L x = d) ∧
      ∀ x ∈ peak z g.body, d ≤ L x ∧ (L x = d → x ∈ g.body) := by
  obtain ⟨L,d,pos,flat⟩ := g.peak_height full
  refine ⟨L,d,pos,flat,?_⟩
  intro x hx
  unfold peak at hx
  rw [← Cone.cone_hull z g.convex] at hx
  rcases hx with e|seg
  · rw [e]
    exact ⟨pos.le,fun eq => (pos.ne eq.symm).elim⟩
  obtain ⟨y,hy,line⟩ := mem_iUnion₂.mp seg
  rw [← insert_endpoints_openSegment] at line
  rcases line with e|e|⟨a,b,ha,_,mass,rfl⟩
  · rw [e]
    exact ⟨pos.le,fun eq => (pos.ne eq.symm).elim⟩
  · rw [e,flat _ hy]
    exact ⟨le_rfl,fun _ => hy⟩
  · have strict : d < L (a • z + b • y) := by
      rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,flat y hy]
      linarith only [mul_lt_mul_of_pos_left pos ha,congrArg (fun r : ℝ => r*d) mass]
    exact ⟨strict.le,fun eq => (strict.ne eq.symm).elim⟩

theorem peak_extreme (full : (interior (peak z g.body)).Nonempty) :
    IsExtreme ℝ (peak z g.body) g.body := by
  obtain ⟨L,d,_,flat,side⟩ := g.peak_level full
  refine ⟨peak_base _ _,?_⟩
  rintro x hx y hy p hp ⟨a,b,ha,hb,mass,rfl⟩
  have eq := flat _ hp
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at eq
  have sum : a * (L x-d) + b * (L y-d) = 0 := by
    linarith only [eq,congrArg (fun r : ℝ => r*d) mass]
  obtain ⟨one,two⟩ := (add_eq_zero_iff_of_nonneg
    (mul_nonneg ha.le (sub_nonneg.mpr (side x hx).1))
    (mul_nonneg hb.le (sub_nonneg.mpr (side y hy).1))).mp sum
  exact ⟨(side x hx).2 (sub_eq_zero.mp ((mul_eq_zero.mp one).resolve_left ha.ne')),
    (side y hy).2 (sub_eq_zero.mp ((mul_eq_zero.mp two).resolve_left hb.ne'))⟩

theorem peak_facet (full : (interior (peak z g.body)).Nonempty) :
    Facet (peak z g.body) g.body := by
  obtain ⟨L,d,pos,flat⟩ := g.peak_height full
  refine ⟨⟨⟨_,(g.corners 0).1⟩,?_,g.convex,g.peak_extreme full⟩,?_⟩
  · intro eq
    have hz : z ∈ peak z g.body := subset_convexHull ℝ _ (mem_insert _ _)
    exact pos.ne (flat z (eq.symm.subset hz)).symm
  · intro S h sub
    have miss : z ∉ S := by
      intro hit
      exact h.2.1 (Set.Subset.antisymm h.2.2.2.1
        (convexHull_min (insert_subset hit sub) h.2.2.1))
    refine Set.Subset.antisymm sub ?_
    rw [PyramidFaces.generated_by_vertices h.2.2.1 h.2.2.2]
    refine convexHull_min ?_ g.convex
    rintro x ⟨(e|b),hs⟩
    · exact (miss (e ▸ hs)).elim
    · exact b

end Quad

namespace Peaks
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {A : Set (Fin F)} {z : Fin F → X}
  {f g : Fin F} (p : Peaks t A z)
include p

theorem full (hf : f ∈ A) : (interior (peak (z f) (Q.quad f).body)).Nonempty := by
  obtain ⟨i,hi⟩ := p.base f hf false
  have inside : (interior (Tet (t.vertices i))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((t.independent i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))
  rw [hi] at inside
  exact inside.mono (interior_mono (fun x hx => (peak_quad Q diag f (z f) x).mpr ⟨false,hx⟩))

theorem base_extreme (hf : f ∈ A) :
    IsExtreme ℝ (peak (z f) (Q.quad f).body) (Q.quad f).body :=
  (Q.quad f).peak_extreme (p.full hf)

theorem base_facet (hf : f ∈ A) :
    Facet (peak (z f) (Q.quad f).body) (Q.quad f).body :=
  (Q.quad f).peak_facet (p.full hf)

theorem contact (hf : f ∈ A) (hg : g ∈ A) :
    IsExtreme ℝ (peak (z f) (Q.quad f).body)
      (peak (z f) (Q.quad f).body ∩ peak (z g) (Q.quad g).body) := by
  by_cases h : f = g
  · rw [h,inter_self]
  · rw [p.inter hf hg h]
    exact (p.base_extreme hf).trans (Q.meet f g)

theorem distinct_bodies :
    Set.InjOn (fun f => peak (z f) (Q.quad f).body) A := by
  intro f hf g hg eq
  apply Q.unique
  exact (p.frontier_eq hf).symm.trans
    ((congrArg (fun S => S ∩ frontier K) eq).trans (p.frontier_eq hg))

end Peaks

#print axioms Quad.peak_height
#print axioms Quad.peak_level
#print axioms Quad.peak_extreme
#print axioms Quad.peak_facet
#print axioms Peaks.full
#print axioms Peaks.base_extreme
#print axioms Peaks.base_facet
#print axioms Peaks.contact
#print axioms Peaks.distinct_bodies

end PolyHex.Prescribed
