import TriBudget

/-!
# Opposite facets of an edge star

The facets missing a point strictly between two vertices of a tetrahedron
are exactly the two opposite those vertices.
-/
namespace PolyHex.Prescribed
open Cubical Set
open scoped Classical

variable {w : Fin 4 → X} {x y z : X}

theorem edge_misses (ind : AffineIndependent ℝ w) (p q : Fin 4)
    (hx : w p = x) (hy : w q = y) (hz : z ∈ openSegment ℝ x y) (a : Fin 4) :
    z ∉ opposite w a ↔ w a = x ∨ w a = y := by
  subst x y
  have base := (opposite_facet ind a).1
  constructor
  · intro miss
    by_cases h : p = a
    · exact Or.inl (congrArg w h.symm)
    by_cases k : q = a
    · exact Or.inr (congrArg w k.symm)
    exact (miss (base.2.2.1.openSegment_subset ((opposite_vertex ind p a).mpr h)
      ((opposite_vertex ind q a).mpr k) hz)).elim
  · intro ha hit
    obtain ⟨left,right⟩ := base.2.2.2.2
      (subset_convexHull ℝ _ (mem_range_self p)) (subset_convexHull ℝ _ (mem_range_self q)) hit hz
    rcases ha with e|e
    · exact (opposite_vertex ind _ _).mp left (ind.injective e.symm)
    · exact (opposite_vertex ind _ _).mp right (ind.injective e.symm)

theorem edge_count (ind : AffineIndependent ℝ w) (p q : Fin 4) (ne : p ≠ q)
    (hx : w p = x) (hy : w q = y) (hz : z ∈ openSegment ℝ x y) :
    (Finset.univ.filter (fun a => z ∉ opposite w a)).card = 2 := by
  have eq : Finset.univ.filter (fun a => z ∉ opposite w a) = {p,q} := by
    ext a
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,edge_misses ind p q hx hy hz,
      Finset.mem_insert,Finset.mem_singleton,← hx,← hy,ind.injective.eq_iff]
  rw [eq,Finset.card_pair ne]

#print axioms edge_misses
#print axioms edge_count

end PolyHex.Prescribed
