import ConeGrid
import Frame

/-! # Projective coordinates on one marked triangular interface -/

namespace PolyHex.Prescribed
open Cubical

/-- The first target vertex is the marked point. Denominators are
    recorded at actual vertices, independently of their order. -/
structure OpeningChart (S : Set X) (x : X) (u : X → ℝ) where
  e : Projection.H ≃ₗ[ℝ] Projection.H
  ref : Fin 3 → X
  target : Fin 3 → X
  ind : AffineIndependent ℝ target
  hull : Tri target = S
  mark : target 0 = x
  send : ∀ j, Projection.F e.toLinearMap (ref j) = target j
  denom : ∀ j, Projection.D e.toLinearMap (ref j) = u (target j)
  pos : ∀ j, 0 < u (target j)

#print axioms OpeningChart
end PolyHex.Prescribed
