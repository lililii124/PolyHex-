import PrescribedBoundary
import CubeOutput

/-!
# Nonvacuous application to the rational unit cube

The twelve boundary edges are checked directly against a coloring of
the eight geometric corners. No previously exhibited mesh is needed
to discharge the parity hypotheses of the general construction.
-/
namespace PolyHex.CubeExample
open Cubical Prescribed Parity

theorem grid_conditions : Conditions grid := by
  let mark : X → Bool := bit ∘ Function.invFun corner
  have value (u : Corner) : mark (corner u) = bit u := by
    exact congrArg bit (Function.leftInverse_invFun corner_injective u)
  have adjacent : ∀ j, Adj (l j) (r j) := by decide
  have edge (j) : addBit (mark (grid.edges j).1) (mark (grid.edges j).2) = true := by
    change addBit (mark (corner (l j))) (mark (corner (r j))) = true
    rw [value,value]
    exact bit_edge _ _ (adjacent j)
  refine ⟨by decide,?_⟩
  intro v h
  have eq := h.endpoints mark
  rw [dot_as_parity] at eq
  simpa only [edge,Bool.and_true] using eq

theorem prescribed_instance : Domain cube ∧ Conditions grid ∧ grid.Rational ∧
    HasMesh grid ∧ ∃ M : Output grid, M.Rational :=
  ⟨domain,grid_conditions,rational_input,
    (prescribed_boundary.1 domain grid).mpr grid_conditions,
    prescribed_boundary.2.1 domain grid grid_conditions rational_input⟩

theorem prescribed_counted (diag : Fin 6 → Bool) :
    ∃ T, Nonempty (Compatible grid diag T) ∧
      ∃ M : Output grid, M.H ≤ 385568 * T ∧ M.Rational := by
  obtain ⟨T,t,rat⟩ := fixed_boundary domain grid diag
  obtain ⟨M,num,rig⟩ := construct domain grid_conditions t
  exact ⟨T,⟨t⟩,M,num,rig (rat rational_input)⟩

#print axioms grid_conditions
#print axioms prescribed_instance
#print axioms prescribed_counted
end PolyHex.CubeExample
