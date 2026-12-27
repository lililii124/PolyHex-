import Prescribed

/-!
  A one-sided neighborhood condition at a point of a quadrilateral.
  The normal functional is fixed before the convex set and witness are chosen.
-/

namespace PolyHex.QuadWedge
open Cubical Prescribed Set

def Side (g : Quad) (z : X) (L : X →ₗ[ℝ] ℝ) : Prop :=
  ∀ ⦃C : Set X⦄, Convex ℝ C → g.body ⊆ C → ∀ ⦃p : X⦄, p ∈ C → 0 < L (p - z) →
    ∃ U : Set X, IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, 0 ≤ L (x - z) → x ∈ C

#print axioms Side

end PolyHex.QuadWedge
