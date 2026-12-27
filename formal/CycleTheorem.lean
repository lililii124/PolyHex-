import CycleEdges
import CubeMeshSkin

/-!
# Formulation with unordered cycles and geometric face lattices

The input counts ordinary finite sets of endpoint pairs. The output
uses only convex bodies, their face lattices, the intersection rule,
and the prescribed boundary facets. The equivalence preserves the
rationality assertion and the same uniform linear bound.
-/

namespace PolyHex.Prescribed
open Cubical
variable {K : Set X} {F q q' H : ℕ}

theorem Grid.conditions_congr {Q : Grid K F q} {R : Grid K F q'}
    (same : Q.unorderedEdges = R.unorderedEdges) : Conditions Q ↔ Conditions R := by
  rw [Q.conditions_iff_unordered, R.conditions_iff_unordered,
    Grid.CycleConditions, Grid.CycleConditions, same]

theorem Grid.conditions_of_same_quads {Q : Grid K F q} {R : Grid K F q'}
    (same : Q.quad = R.quad) : Conditions Q ↔ Conditions R := by
  apply Grid.conditions_congr
  ext e
  rw [Q.mem_unorderedEdges, R.mem_unorderedEdges, same]

theorem LatticeMesh.cycle_necessary {Q : Grid K F q} (L : LatticeMesh Q H) :
    Q.CycleConditions := Q.conditions_iff_unordered.mp L.necessary

theorem LatticeMesh.even_boundaries {Q : Grid K F q} (L : LatticeMesh Q H)
    {E : Finset (Set X)} (sub : E ⊆ Q.unorderedEdges) (b : Unordered.Bounds K E) :
    E.card % 2 = 0 :=
  L.cycle_necessary.2 E sub (Q.bounds_evenDegrees sub b) b

def CycleLatticeTheorem : Prop :=
  (∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q,
    (∃ H, Nonempty (LatticeMesh Q H)) ↔ Q.CycleConditions) ∧
  (∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q, Q.CycleConditions →
    Q.Rational → ∃ H, ∃ L : LatticeMesh Q H, L.Rational) ∧
  (∃ c : ℕ, ∀ {K : Set X} {F q T : ℕ}, Domain K → ∀ Q : Grid K F q,
    Q.CycleConditions → ∀ diag, Nonempty (Compatible Q diag T) →
      ∃ H ≤ c * T, Nonempty (LatticeMesh Q H))

theorem cycle_lattice_theorem_iff : CycleLatticeTheorem ↔ TheoremOne := by
  rw [← lattice_theorem_iff]
  simp only [CycleLatticeTheorem, LatticeTheorem, Grid.conditions_iff_unordered]

#print axioms Grid.conditions_congr
#print axioms Grid.conditions_of_same_quads
#print axioms LatticeMesh.cycle_necessary
#print axioms LatticeMesh.even_boundaries
#print axioms CycleLatticeTheorem
#print axioms cycle_lattice_theorem_iff

end PolyHex.Prescribed
