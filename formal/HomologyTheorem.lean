import CycleHomology

/-!
# Theorem One with homology classes and cube face lattices

The two characterizations include the same rationality clause and
the same uniform upper bound with a fixed boundary triangulation.
-/
namespace PolyHex.Prescribed
open Cubical
variable {K : Set X} {F q : ℕ}

def HomologyConditions (Q : Grid K F q) (hc : IsClosed K) : Prop :=
  F % 2 = 0 ∧ ∀ v, ∀ h : Q.IsCycle (selectedEdges v),
    Q.cycleClass hc v h = 0 → (selectedEdges v).card % 2 = 0

theorem homology_iff (Q : Grid K F q) (hc : IsClosed K) :
    HomologyConditions Q hc ↔ Conditions Q := (Q.conditions_iff_homology hc).symm

def HomologyTheorem : Prop :=
  (∀ {K : Set X} {F q : ℕ} (d : Domain K) (Q : Grid K F q),
    (∃ H, Nonempty (LatticeMesh Q H)) ↔ HomologyConditions Q d.compact.isClosed) ∧
  (∀ {K : Set X} {F q : ℕ} (d : Domain K) (Q : Grid K F q),
    HomologyConditions Q d.compact.isClosed → Q.Rational →
      ∃ H, ∃ L : LatticeMesh Q H, L.Rational) ∧
  (∃ c : ℕ, ∀ {K : Set X} {F q T : ℕ} (d : Domain K) (Q : Grid K F q),
    HomologyConditions Q d.compact.isClosed → ∀ diag, Nonempty (Compatible Q diag T) →
      ∃ H ≤ c * T, Nonempty (LatticeMesh Q H))

theorem homology_theorem_iff : HomologyTheorem ↔ TheoremOne := by
  rw [← lattice_theorem_iff]
  simp only [HomologyTheorem,LatticeTheorem,homology_iff]

#print axioms HomologyConditions
#print axioms homology_iff
#print axioms HomologyTheorem
#print axioms homology_theorem_iff
end PolyHex.Prescribed
