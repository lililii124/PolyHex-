import PeakUnique
import ResidualKernel
import LocalExceptions
import NoncollinearSites

/-!
# Face adjacency of the remaining tetrahedra

Two tetrahedra count as neighbors only across a maximal proper face of
both of them. On a pyramid, a point in an interior contact with another
cell lies on a lateral triangle, whose neighbor also contains the apex.
-/
namespace PolyHex.Prescribed
open Cubical Set

theorem noncollinear_facet {w : Fin 4 → X} (ind : AffineIndependent ℝ w)
    {A : Set X} (h : ProperFace (Tet w) A) (big : ¬ Collinear ℝ A) :
    Facet (Tet w) A := by
  have gen := PyramidFaces.generated_by_vertices h.2.2.1 h.2.2.2
  have large : ¬ Collinear ℝ (range w ∩ A) := by
    intro c
    apply big
    exact collinear_of_span c (gen.subset.trans (convexHull_subset_affineSpan _))
  obtain ⟨s,is,sub⟩ := three_sites large
  have f := TriangleNeighbors.facet ind is
    (PyramidFaces.subset_extreme ind (sub.trans inter_subset_left))
  have eq := f.2 A h (convexHull_min (sub.trans inter_subset_right) h.2.2.1)
  rw [← eq]
  exact f

namespace Peaks
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

abbrev chunk (i : p.Leftover) : Set X := Tet (r.vertices i.val)

def Adjacent (i j : p.Leftover) : Prop :=
  Facet (p.chunk i) (p.chunk i ∩ p.chunk j) ∧ Facet (p.chunk j) (p.chunk i ∩ p.chunk j)

theorem adj_symm (i j) (a : p.Adjacent i j) : p.Adjacent j i := by
  unfold Adjacent
  rw [inter_comm]
  exact ⟨a.2,a.1⟩

theorem proper_contact (i j : p.Index) (ne : i ≠ j)
    (hit : (p.region i ∩ p.region j).Nonempty) :
    ProperFace (p.region i) (p.region i ∩ p.region j) := by
  refine ⟨hit,?_,(p.convex i).inter (p.convex j),p.meet i j⟩
  intro eq
  obtain ⟨x,hx⟩ := p.interior_nonempty i
  exact ne (p.private_point i x hx j (eq.symm.subset (interior_subset hx)).2).symm

theorem adj_of_large (i j : p.Leftover) (ne : i ≠ j)
    (big : ¬ Collinear ℝ (p.chunk i ∩ p.chunk j)) : p.Adjacent i j := by
  have hit : (p.chunk i ∩ p.chunk j).Nonempty := by
    by_contra empty
    apply big
    rw [not_nonempty_iff_eq_empty.mp empty]
    exact collinear_empty ℝ X
  have ab : Sum.inr i ≠ (Sum.inr j : p.Index) := fun h => ne (Sum.inr.inj h)
  refine ⟨noncollinear_facet (r.independent i.val)
    (p.proper_contact _ _ ab hit) big,?_⟩
  rw [inter_comm] at hit big ⊢
  exact noncollinear_facet (r.independent j.val) (p.proper_contact _ _ ab.symm hit) big

noncomputable def neighbor (f : Fin F) (a : Fin 4) : p.Leftover :=
  Classical.choose (p.side_neighbor f a)

theorem neighbor_spec (f a) :
    p.region (.inl f) ∩ p.chunk (p.neighbor f a) = p.side f a ∧
      Facet (p.chunk (p.neighbor f a)) (p.side f a) :=
  Classical.choose_spec (p.side_neighbor f a)

theorem neighbor_apex (f a) : z f ∈ p.chunk (p.neighbor f a) :=
  (p.neighbor_spec f a).2.1.2.2.2.1 (subset_convexHull ℝ _ (mem_insert _ _))

theorem by_side {x : X} (xi : x ∈ interior K) (f : Fin F) (j : p.Leftover)
    (a : x ∈ p.region (.inl f)) (b : x ∈ p.chunk j) :
    ∃ k, x ∈ p.chunk (p.neighbor f k) := by
  have h := p.proper_contact (.inl f) (.inr j) (by simp) ⟨x,a,b⟩
  rcases p.proper_cases (mem_univ f) h with onBase | ⟨k,hk⟩
  · exact (((Q.skin x).mpr ⟨f,onBase ⟨a,b⟩⟩).2 xi).elim
  · exact ⟨k,(p.neighbor_spec f k).2.1.2.2.2.1 (hk ⟨a,b⟩)⟩

#print axioms adj_symm
#print axioms proper_contact
#print axioms adj_of_large
#print axioms neighbor
#print axioms neighbor_spec
#print axioms neighbor_apex
#print axioms by_side

end Peaks
#print axioms noncollinear_facet
end PolyHex.Prescribed
