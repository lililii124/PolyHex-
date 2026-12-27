import Reflection
import HexSupport

/-! Coordinates for the reflection construction and its image in real three-space. -/
namespace PolyHex.Reflection
open Set
noncomputable section

def flat : Point ≃ₗ[ℝ] Cubical.X where
  toFun v := ![v.1 0,v.1 1,v.2]
  invFun z := (![z 0,z 1],z 2)
  left_inv v := by
    apply Prod.ext
    · funext i
      fin_cases i <;> rfl
    · rfl
  right_inv z := by
    funext i
    fin_cases i <;> rfl
  map_add' v w := by
    funext i
    fin_cases i <;> rfl
  map_smul' r v := by
    funext i
    fin_cases i <;> rfl

theorem flat_apply (v : Point) : flat v = ![v.1 0,v.1 1,v.2] := rfl

theorem flat_symm (z : Cubical.X) : flat.symm z = (![z 0,z 1],z 2) := rfl

def flip : Point ≃ₗ[ℝ] Point where
  toFun := mirror
  invFun := mirror
  left_inv v := by simp [mirror]
  right_inv v := by simp [mirror]
  map_add' v w := by simp [mirror,add_comm]
  map_smul' r v := by simp [mirror]

theorem flip_apply (v : Point) : flip v = mirror v := rfl

#print axioms flat
#print axioms flat_apply
#print axioms flat_symm
#print axioms flip
#print axioms flip_apply
end
end PolyHex.Reflection
