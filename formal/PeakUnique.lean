import TriangleSides
import PeakNeighbor
import CoarseMesh

/-!
# Uniqueness across a triangular facet

On either side of a triangle at most one full-dimensional coarse cell
contains the whole triangle. This applies both to pyramid sides and to
interfaces between the remaining tetrahedra.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical TriangleNeighbors
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  {t : Fin 3 → X}

theorem triangle_neighbor_unique (ind : AffineIndependent ℝ t) (i j k : p.Index)
    (subi : Tri t ⊆ p.region i) (subj : Tri t ⊆ p.region j)
    (subk : Tri t ⊆ p.region k) (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  obtain ⟨L,c,nz,flat,span⟩ := plane ind
  let upper (a : p.Index) := ∃ x ∈ interior (p.region a), c < L x
  let lower (a : p.Index) := ∃ x ∈ interior (p.region a), -c < (-L) x
  have takes (a : p.Index) : upper a ∨ lower a := by
    obtain ⟨x,hx,ne⟩ := FacetGeometry.off_plane isOpen_interior (p.interior_nonempty a) nz (t 0)
    have m : t 0 ∈ Tri t := subset_convexHull ℝ _ (mem_range_self 0)
    rw [map_sub,flat _ m] at ne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp ne) with h|h
    · exact Or.inr ⟨x,hx,neg_lt_neg h⟩
    · exact Or.inl ⟨x,hx,h⟩
  have eq_up {a b : p.Index} (sa : Tri t ⊆ p.region a) (sb : Tri t ⊆ p.region b)
      (ha : upper a) (hb : upper b) : a = b := by
    obtain ⟨x,hx,hit⟩ := shared_interior sa sb (p.convex a) (p.convex b) (p.meet a b)
      flat span ha hb
    exact (p.private_point a x hx b hit).symm
  have negFlat (x) (hx : x ∈ Tri t) : (-L) x = -c := congrArg Neg.neg (flat x hx)
  have negSpan (x) (hx : (-L) x = -c) : x ∈ affineSpan ℝ (range t) :=
    span x (neg_injective hx)
  have eq_down {a b : p.Index} (sa : Tri t ⊆ p.region a) (sb : Tri t ⊆ p.region b)
      (ha : lower a) (hb : lower b) : a = b := by
    obtain ⟨x,hx,hit⟩ := shared_interior sa sb (p.convex a) (p.convex b) (p.meet a b)
      negFlat negSpan ha hb
    exact (p.private_point a x hx b hit).symm
  rcases takes i with h|h
  · exact eq_down subj subk
      ((takes j).resolve_left (fun u => ij (eq_up subi subj h u)))
      ((takes k).resolve_left (fun u => ik (eq_up subi subk h u)))
  · exact eq_up subj subk
      ((takes j).resolve_right (fun u => ij (eq_down subi subj h u)))
      ((takes k).resolve_right (fun u => ik (eq_down subi subk h u)))

theorem side_neighbor_unique (f : Fin F) (a : Fin 4) :
    ∃! i : p.Leftover,
      peak (z f) (Q.quad f).body ∩ Tet (r.vertices i.val) = p.side f a ∧
      Facet (Tet (r.vertices i.val)) (p.side f a) := by
  obtain ⟨i,eq,fac⟩ := p.side_neighbor f a
  refine ⟨i,⟨eq,fac⟩,?_⟩
  rintro j ⟨_,fj⟩
  have h := p.side_hull f a
  exact Sum.inr.inj (p.triangle_neighbor_unique (p.side_independent (mem_univ f) a)
    (.inl f) (.inr j) (.inr i)
    (h.subset.trans (p.side_extreme (mem_univ f) a).1)
    (h.subset.trans fj.1.2.2.2.1) (h.subset.trans fac.1.2.2.2.1)
    (by simp) (by simp))

#print axioms triangle_neighbor_unique
#print axioms side_neighbor_unique

end PolyHex.Prescribed.Peaks
