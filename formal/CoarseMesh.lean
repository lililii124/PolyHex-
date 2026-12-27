import CoarseRegions
import PeakMixed

/-!
# The geometric coarse complex

Combining the two cones under each quadrilateral removes the diagonal
without subdividing its neighbors. The exterior facets of the resulting
convex cells are exactly the original quadrilaterals.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

theorem meet (i j : p.Index) : IsExtreme ℝ (p.region i) (p.region i ∩ p.region j) := by
  rcases i with f|a <;> rcases j with g|b
  · exact p.contact (mem_univ f) (mem_univ g)
  · exact (p.mixed f b.val b.property).1
  · exact (p.mixed g a.val a.property).2
  · exact r.contact a.val b.val

theorem unlike (f : Fin F) (i : p.Leftover) : p.region (.inl f) ≠ p.region (.inr i) := by
  intro eq
  exact p.no_diag f i.val i.property (eq.subset (peak_base _ _ (Q.diag_body diag f)))

theorem region_injective : Function.Injective p.region := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (p.distinct_bodies (mem_univ i) (mem_univ j) h)
  · exact (p.unlike i j h).elim
  · exact (p.unlike j i h.symm).elim
  · exact congrArg Sum.inr (Subtype.ext (r.nodup h))

theorem exact_skin (S : Set X) :
    ((∃ i, Facet (p.region i) S) ∧ S ⊆ frontier K) ↔ ∃ f, S = (Q.quad f).body := by
  constructor
  · rintro ⟨⟨(f|i),fac⟩,skin⟩
    · refine ⟨f,fac.2 _ (p.base_facet (mem_univ f)).1 ?_⟩
      rw [← p.frontier_eq (mem_univ f)]
      exact subset_inter fac.1.2.2.2.1 skin
    · obtain ⟨g,b,eq⟩ := (r.skin S).mp ⟨⟨i.val,fac⟩,skin⟩
      have hit := (Q.diag_through diag g (g,b)).mpr rfl
      exact (p.no_diag g i.val i.property (fac.1.2.2.2.1 (eq.symm.subset hit))).elim
  · rintro ⟨f,rfl⟩
    exact ⟨⟨.inl f,p.base_facet (mem_univ f)⟩,fun x hx => (Q.skin x).mpr ⟨f,hx⟩⟩

theorem private_point (i : p.Index) (x) (hx : x ∈ interior (p.region i)) (j)
    (hit : x ∈ p.region j) : j = i := by
  have a := FacetGeometry.extreme_interior (p.meet i j) hx ⟨interior_subset hx,hit⟩
  have sub : p.region i ⊆ p.region j := a.symm.subset.trans inter_subset_right
  have b := FacetGeometry.extreme_interior (p.meet j i) (interior_mono sub hx)
    ⟨hit,interior_subset hx⟩
  exact p.region_injective (b.symm.trans ((inter_comm _ _).trans a))

#print axioms meet
#print axioms unlike
#print axioms region_injective
#print axioms exact_skin
#print axioms private_point
end PolyHex.Prescribed.Peaks
