import Prescribed

/-! Local visibility near a boundary vertex, before restricting to its closed star. -/

namespace PolyHex.Prescribed
open Set Cubical

/-- An open set of viewpoints accumulates at v. Every nearby point of K
    can be joined to each of these viewpoints by a closed segment in K. -/
def LocalKernel (K : Set X) (v : X) : Prop :=
  ∃ U W : Set X, IsOpen U ∧ v ∈ U ∧ IsOpen W ∧ v ∈ closure W ∧
    ∀ y ∈ U ∩ K, ∀ z ∈ W, segment ℝ y z ⊆ K

#print axioms LocalKernel

end PolyHex.Prescribed
