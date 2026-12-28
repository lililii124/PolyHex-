import SingularHomology

/-! Extra 4.35 application tests for the inherited cycle group and simplex map. -/
namespace PolyHex.Singular.F2
open Set

example (K : Set (Fin 3 → ℝ)) :
    cycleAdd K = Submodule.addCommGroup (cycles K) := rfl

example {K : Set (Fin 3 → ℝ)} (σ : Triangle K) :
    (toSimplex σ).map = extend σ := rfl

example {K : Set (Fin 3 → ℝ)} (z : OneChain K) (h : boundary₁ z = 0) :
    homologyClass z h = 0 ↔ z ∈ LinearMap.range boundary₂ :=
  homologyClass_zero z h

#print axioms cycleAdd
#print axioms homologyClass_zero
end PolyHex.Singular.F2
