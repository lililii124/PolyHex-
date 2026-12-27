import Turns
import Cubical

/-!
# The two pyramid turns in real space

A single positive integer clears all denominators along each turn.
The middle layers use the original integer recurrences from §4.
-/
namespace PolyHex.Turns

def Quad.vertex (B : Quad) : Fin 4 → Point := ![B.a,B.b,B.c,B.d]

noncomputable def Point.real (p : Point) (den : ℤ) : Cubical.X :=
  ![(p.x : ℝ) / den,(p.y : ℝ) / den,(p.z : ℝ) / den]

noncomputable def Quad.real (B : Quad) (den : ℤ) (j : Fin 4) : Cubical.X :=
  (B.vertex j).real den

def turn (b : Bool) : Turn := if b then shifted else straight

theorem den_pos (b : Bool) : 0 < (turn b).den := by cases b <;> decide

def caps (b : Bool) : Fin 5 → Quad :=
  let t := turn b
  ![scaled t.den X,scaled t.den R,U t,V t,Y t]

noncomputable def layer (b : Bool) (k : Fin 5) : Fin 4 → Cubical.X :=
  (caps b k).real (turn b).den

#print axioms Quad.vertex
#print axioms Point.real
#print axioms Quad.real
#print axioms turn
#print axioms den_pos
#print axioms caps
#print axioms layer

end PolyHex.Turns
