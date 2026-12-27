import PlaneCheck
import TetPassage

/-!
# Strict supporting planes for the two tetrahedral passages

The integer tables are the ordered aperture coordinates multiplied
by 36. The equalities below bind the tables to the actual formulas.
-/
namespace PolyHex.TetPassage
open Cubical HexSupport

private def source (m : Bool) : Turns.Quad :=
  if m then ⟨⟨10,16,0⟩,⟨9,12,0⟩,⟨14,8,0⟩,⟨15,12,0⟩⟩
  else ⟨⟨10,10,0⟩,⟨15,9,0⟩,⟨14,14,0⟩,⟨9,15,0⟩⟩

private def target (m : Bool) : Turns.Quad :=
  if m then ⟨⟨10,0,16⟩,⟨9,0,12⟩,⟨14,0,8⟩,⟨15,0,12⟩⟩
  else ⟨⟨10,0,10⟩,⟨15,0,9⟩,⟨14,0,14⟩,⟨9,0,15⟩⟩

private theorem source_eq (m : Bool) : Aperture.corner (entry m) = (source m).real 36 := by
  funext j i
  cases m <;> fin_cases j <;> fin_cases i <;>
    norm_num [Aperture.corner,StellarMap.evaluate_apply,Fin.sum_univ_three,
      Aperture.coeff,entry,v,Frame.referenceTetra,source,
      Turns.Quad.real,Turns.Quad.vertex,Turns.Point.real] <;> rfl

private theorem target_eq (m : Bool) : Aperture.corner (exit m) = (target m).real 36 := by
  funext j i
  cases m <;> fin_cases j <;> fin_cases i <;>
    norm_num [Aperture.corner,StellarMap.evaluate_apply,Fin.sum_univ_three,
      Aperture.coeff,exit,v,Frame.referenceTetra,target,
      Turns.Quad.real,Turns.Quad.vertex,Turns.Point.real] <;> rfl

private theorem supports (m : Bool) : Integer.Valid (source m) (target m) := by
  cases m <;> decide

theorem planes (m : Bool) :
    Nonempty (Planes (stack (Aperture.corner (entry m)) (Aperture.corner (exit m)))) := by
  rw [source_eq,target_eq]
  exact Integer.planes (by decide) (supports m)

#print axioms source_eq
#print axioms target_eq
#print axioms supports
#print axioms planes

end PolyHex.TetPassage
