import PlaneCheck

/-!
# Strict supporting planes for the eight pyramid frusta

The checker reads the integer layers of each turn directly. Every
row includes equality on one quadrilateral and strict separation
from each of the four corners on its opposite side.
-/
namespace PolyHex.Turns
open HexSupport

theorem supports (b : Bool) (k : Fin 4) :
    Integer.Valid (caps b k.castSucc) (caps b k.succ) := by
  cases b <;> fin_cases k <;> decide

theorem planes (b : Bool) (k : Fin 4) :
    Nonempty (Planes (stack (layer b k.castSucc) (layer b k.succ))) :=
  Integer.planes (den_pos b) (supports b k)

#print axioms supports
#print axioms planes

end PolyHex.Turns
