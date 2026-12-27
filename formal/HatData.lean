import TheoremOne
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Scalar nodal interpolation at an interior vertex
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

structure Hat (t : Compatible Q diag T) (v : X) where
  f : X → ℝ
  at_v : f v = 1
  other : ∀ i j, t.vertices i j ≠ v → f (t.vertices i j) = 0
  outside : ∀ x, x ∉ interior K → f x = 0
  piece : ∀ i, ∃ L : X →ᵃ[ℝ] ℝ, ∀ x ∈ Tet (t.vertices i), f x = L x

#print axioms Hat
end PolyHex.Prescribed.Compatible
