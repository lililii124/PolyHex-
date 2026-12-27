import FittedChannels
import RouteRational
import BoundaryStart
import CycleTheorem

/-!
# Prescribed quadrilateral boundary, Theorem 1

The size statement below starts with any compatible tetrahedralization.
The two existence statements make their own such choice. The constant
comes from 19 frusta of 332 cells and 490 tetrahedra of at most 774 cells
per input tetrahedron. The face lattice version counts unordered cycles.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem construct (d : Domain K) (h : Conditions Q) (t : Compatible Q diag T) :
    ∃ M : Output Q, M.H ≤ 385568 * T ∧ (t.Rational → M.Rational) := by
  by_cases ht : t.Rational
  · obtain ⟨B,ha,hr⟩ := routed_rational d h t ht
    obtain ⟨G,num,rat⟩ := B.filled
    exact ⟨G,num,fun _ => rat ha hr⟩
  · obtain ⟨B⟩ := routed_of_compatible d h t
    obtain ⟨G,num,_⟩ := B.filled
    exact ⟨G,num,fun h => (ht h).elim⟩

theorem prescribed_boundary : TheoremOne := by
  refine remaining.mpr ⟨?_,?_,385568,?_⟩
  · intro K F q d Q h
    obtain ⟨_,t,_⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨G,_⟩ := construct d h t
    exact ⟨G⟩
  · intro K F q d Q h hq
    obtain ⟨_,t,rat⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨G,_,rg⟩ := construct d h t
    exact ⟨G,rg (rat hq)⟩
  · intro K F q T d Q h diag ht
    obtain ⟨t⟩ := ht
    obtain ⟨G,num,_⟩ := construct d h t
    exact ⟨G,num⟩

theorem cycle_lattice_boundary : CycleLatticeTheorem :=
  cycle_lattice_theorem_iff.mpr prescribed_boundary

#print axioms construct
#print axioms prescribed_boundary
#print axioms cycle_lattice_boundary
end PolyHex.Prescribed
