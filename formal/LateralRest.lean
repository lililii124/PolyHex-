import Residue
import FacetGeometry

/-!
# Lateral faces belong to the closed remainder

At any point of a proper face away from all other cells and from the
parent boundary, removing the closed remainder would leave an open
neighborhood in a single cell. This would make that point interior
to the cell. On a lateral quadrilateral we apply the observation on
every open chord from the diagonal crossing and then take closures.
-/
namespace PolyHex.Prescribed
open Set Cubical

namespace SolidHex

/-- Along such a chord no other facet can be reached until its endpoint. -/
theorem diagonal_chord (c : SolidHex) {f g : Fin 6} (ne : f ≠ g)
    {z : X} (d₀ : z ∈ openSegment ℝ ((c.face f).v 0) ((c.face f).v 2))
    (d₁ : z ∈ openSegment ℝ ((c.face f).v 1) ((c.face f).v 3))
    {y : X} (hy : y ∈ (c.face f).body) :
    Disjoint (openSegment ℝ z y) (c.face g).body := by
  have hz := (c.face f).convex.openSegment_subset
    ((c.face f).corners 0).1 ((c.face f).corners 2).1 d₀
  have a := c.facet f
  have b := c.facet g
  apply disjoint_left.mpr
  intro x h hx
  have zg := (b.1.2.2.2.2 (c.face_sub f hz) (c.face_sub f hy) hx h).1
  have ex : IsExtreme ℝ (c.face f).body ((c.face f).body ∩ (c.face g).body) :=
    (a.1.2.2.2.inter b.1.2.2.2).mono (c.face_sub f) inter_subset_left
  have sub := (c.face f).center_forces ex ((c.face f).convex.inter (c.face g).convex)
    ⟨hz,zg⟩ d₀ d₁
  exact ne (c.distinct (a.2 _ b.1 (sub.trans inter_subset_right)))

#print axioms diagonal_chord
end SolidHex

namespace Peaks.Retained.RouteMarks.Openings.Batch
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {u : p.Part R.split} (B : O.Batch u)

theorem exposed_rest {i : Fin B.size} {f : Fin 6} {x : X}
    (face : x ∈ ((B.hex i).face f).body)
    (inside : x ∈ interior (p.piece R.split u))
    (alone : ∀ j, i ≠ j → x ∉ (B.hex j).cell.body) : x ∈ B.rest := by
  by_contra miss
  let other := ⋃ j : {k // i ≠ k}, (B.hex j.val).cell.body
  have cl : IsClosed other :=
    isClosed_iUnion_of_finite (fun j => (B.hex j.val).cell.closed)
  have away : x ∉ other := by
    intro hit
    obtain ⟨j,hj⟩ := mem_iUnion.mp hit
    exact alone j.val j.property hj
  have sub : interior (p.piece R.split u) \ (B.rest ∪ other) ⊆ (B.hex i).cell.body := by
    rintro y ⟨hy,no⟩
    have hs := (B.rest_cover.subset (interior_subset hy)).resolve_left (fun h => no (Or.inl h))
    obtain ⟨j,hj⟩ := (B.support_iff y).mp hs
    by_cases eq : i = j
    · exact eq.symm ▸ hj
    · exact (no (Or.inr (mem_iUnion.mpr ⟨⟨j,eq⟩,hj⟩))).elim
  have int := interior_maximal sub (isOpen_interior.sdiff (B.rest_closed.union cl))
    ⟨inside,fun h => h.elim miss away⟩
  have proper := ((B.hex i).facet f).1
  exact proper.2.1 (FacetGeometry.extreme_interior proper.2.2.2 int face)

variable (i : Fin B.size) (f : Fin 6)
  (boundary : (B.hex i).cell.body ∩ frontier (p.piece R.split u) ⊆
    ((B.hex i).face 4).body ∪ ((B.hex i).face 5).body)
  (other : ∀ j, i ≠ j → (B.hex i).cell.body ∩ (B.hex j).cell.body ⊆
    ((B.hex i).face 4).body ∪ ((B.hex i).face 5).body)
  (h4 : f ≠ 4) (h5 : f ≠ 5)

include boundary other h4 h5

theorem lateral_rest : ((B.hex i).face f).body ⊆ B.rest := by
  obtain ⟨z,d₀,d₁⟩ := ((B.hex i).face f).diagonals
  have hz := ((B.hex i).face f).convex.openSegment_subset
    (((B.hex i).face f).corners 0).1 (((B.hex i).face f).corners 2).1 d₀
  intro y hy
  have chord : openSegment ℝ z y ⊆ B.rest := by
    intro x hx
    have face := ((B.hex i).face f).convex.openSegment_subset hz hy hx
    have mem := (B.hex i).face_sub f face
    have away : x ∉ ((B.hex i).face 4).body ∪ ((B.hex i).face 5).body :=
      fun h => h.elim (disjoint_left.mp ((B.hex i).diagonal_chord h4 d₀ d₁ hy) hx)
        (disjoint_left.mp ((B.hex i).diagonal_chord h5 d₀ d₁ hy) hx)
    refine B.exposed_rest face ?_ (fun j ne hit => away (other j ne ⟨mem,hit⟩))
    by_contra out
    exact away (boundary ⟨mem,subset_closure (B.inside i mem),out⟩)
  exact closure_minimal chord B.rest_closed
    (segment_subset_closure_openSegment (right_mem_segment ℝ z y))

theorem lateral_frontier : ((B.hex i).face f).body ⊆ frontier B.rest :=
  (subset_inter (B.lateral_rest i f boundary other h4 h5) ((B.hex i).face_sub f)).trans
    ((B.rest_inter_cell i).subset.trans inter_subset_left)

#print axioms exposed_rest
#print axioms lateral_rest
#print axioms lateral_frontier
end Peaks.Retained.RouteMarks.Openings.Batch
end PolyHex.Prescribed
