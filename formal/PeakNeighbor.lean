import TriangleNeighbors
import PeakSideFacets

/-!
# Neighbors of the four pyramid sides

The relative center of each lateral triangle is interior to K. A second
coarse cell containing that center contains the entire triangle. It cannot
be a different pyramid, since two different pyramids meet only on K's
frontier. Maximality gives the exact common facet.
-/

namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

theorem side_neighbor (f : Fin F) (a : Fin 4) :
    ∃ i : p.Leftover,
      peak (z f) (Q.quad f).body ∩ Tet (r.vertices i.val) = p.side f a ∧
      Facet (Tet (r.vertices i.val)) (p.side f a) := by
  let tri := ![z f,(Q.quad f).v a,(Q.quad f).v (a+1)]
  let x := Center.mean (range tri)
  have rad := Center.radial (finite_range tri) (range_nonempty tri)
  have hull : convexHull ℝ (range tri) = p.side f a := p.side_hull f a
  rw [hull] at rad
  have fac := p.side_facet (mem_univ f) a
  have sub := fac.1.2.2.2.1
  have xp := sub rad.member
  have miss : x ∉ (Q.quad f).body := by
    intro hit
    apply p.side_not_base (mem_univ f) a
    have tr := p.base_extreme (mem_univ f)
    have tr' : IsExtreme ℝ (peak (z f) (Q.quad f).body)
        (peak (z f) (Q.quad f).body ∩ (Q.quad f).body) := by
      rw [inter_eq_self_of_subset_right tr.1]
      exact tr
    exact FlagContact.center_forces rad (FlagContact.contact_down tr' fac.1.2.2.2
      IsExtreme.rfl) hit
  have inner : x ∈ interior K := by
    by_contra out
    have fr : x ∈ frontier K := ⟨subset_closure (p.subset (mem_univ f) xp),out⟩
    exact miss ((p.frontier_eq (mem_univ f)).subset ⟨xp,fr⟩)
  obtain ⟨j,ne,hj⟩ := TriangleNeighbors.second p.region p.cover
    (fun k => (p.compact k).isClosed) (.inl f) fac.1 rad.member inner
  rcases j with g|i
  · have diff : f ≠ g := fun e => ne (congrArg Sum.inl e.symm)
    exact (miss (((p.inter (mem_univ f) (mem_univ g) diff).subset ⟨xp,hj⟩).1)).elim
  obtain ⟨ex,rev⟩ := p.mixed f i.val i.property
  have inside : p.side f a ⊆ Tet (r.vertices i.val) :=
    FlagContact.center_forces rad (FlagContact.contact_down ex fac.1.2.2.2 IsExtreme.rfl) hj
  have neq : peak (z f) (Q.quad f).body ∩ Tet (r.vertices i.val) ≠ peak (z f) (Q.quad f).body := by
    intro e
    exact p.no_diag f i.val i.property (e.symm.subset (peak_base _ _ (Q.diag_body diag f))).2
  have eq := (fac.2 (peak (z f) (Q.quad f).body ∩ Tet (r.vertices i.val))
    ⟨⟨x,xp,hj⟩,neq,(convex_convexHull ℝ _).inter
    (convex_convexHull ℝ _),ex⟩ (subset_inter sub inside)).symm
  refine ⟨i,eq,?_⟩
  rw [inter_comm,eq,← p.side_hull] at rev
  rw [← p.side_hull]
  exact TriangleNeighbors.facet (r.independent _) (p.side_independent (mem_univ f) a) rev

#print axioms side_neighbor

end PolyHex.Prescribed.Peaks
