import CubeExample
import Prescribed

namespace PolyHex.CubeExample
open Cubical
noncomputable section

def axis (f : Fin 6) : Fin 3 := ⟨f.val / 2, by omega⟩
def high (f : Fin 6) : Bool := decide (f.val % 2 = 1)
def side (f : Fin 6) : Set X := {x | x ∈ cube ∧ x (axis f) = val (high f)}

theorem side_index : ∀ i : Fin 3, ∀ b : Bool, ∃ f : Fin 6, axis f = i ∧ high f = b := by
  decide

theorem index_unique : ∀ f g, axis f = axis g → high f = high g → f = g := by
  decide

#print axioms side_index
#print axioms index_unique
end
end PolyHex.CubeExample
