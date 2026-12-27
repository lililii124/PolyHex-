import BeltHex
import SideRational

/-!
# Rational vertices of a reflected belt

The two horizontal endpoints and the height determine all coordinates.
Conversely, the two original endpoints and half the height occur among
the coordinates of the eight corners.
-/

namespace PolyHex.Reflection
open Cubical Prescribed Rational
variable {ι : Type*} (P : Supports ι)

theorem beltProfile_rational (eta : Scalar P.η) (j : Fin 4) :
    Scalar (beltProfile P j).1 ∧ Scalar (beltProfile P j).2 := by
  have two : Scalar 2 := ⟨2, by norm_num⟩
  have three : Scalar 3 := ⟨3, by norm_num⟩
  have neg : Scalar (-P.η) := by simpa only [zero_sub] using Scalar.zero.sub eta
  fin_cases j
  · exact ⟨Scalar.one, Scalar.zero⟩
  · exact ⟨Scalar.one.div two, eta.div two⟩
  · exact ⟨Scalar.one.div three, Scalar.zero⟩
  · exact ⟨Scalar.one.div two, neg.div two⟩

theorem beltEnd_rational (eta : Scalar P.η) {v : Plane} (hv : Coords v) (j : Fin 4) :
    RationalPoint (beltEnd P v j) := by
  obtain ⟨t, y⟩ := beltProfile_rational P eta j
  change RationalPoint (flat (beltPoint P v j))
  rw [beltPoint_apply, flat_rational_iff]
  exact ⟨fun i => t.mul (hv i), y⟩

variable {v w : Plane} (h : LinearIndependent ℝ ![v,w])

theorem beltHex_rational (eta : Scalar P.η) (hv : Coords v) (hw : Coords w) (u : Corner) :
    RationalPoint ((beltHex P h).cell.corner u) := by
  rw [beltHex_corner, HexSupport.stack]
  split
  · exact beltEnd_rational P eta hw _
  · exact beltEnd_rational P eta hv _

theorem beltHex_rational_iff :
    (∀ u, RationalPoint ((beltHex P h).cell.corner u)) ↔ Scalar P.η ∧ Coords v ∧ Coords w := by
  refine ⟨?_, fun r => beltHex_rational P h r.1 r.2.1 r.2.2⟩
  intro rat
  have a : RationalPoint (flat ((1:ℝ) • v, 0)) := rat (false, false, false)
  have b : RationalPoint (flat ((1:ℝ) • w, 0)) := rat (false, false, true)
  have half : Scalar (P.η / 2) := rat (true, false, false) 2
  rw [one_smul] at a b
  refine ⟨?_, ((flat_rational_iff _).mp a).1, ((flat_rational_iff _).mp b).1⟩
  simpa only [div_add_div_same, add_self_div_two] using half.add half

theorem beltHex_vertex_rational (eta : Scalar P.η) (hv : Coords v) (hw : Coords w)
    (f : Fin 6) (j : Fin 4) : RationalPoint (((beltHex P h).face f).v j) := by
  let C := beltHex P h
  have hx := (C.facet f).1.2.2.2.extremePoints_subset_extremePoints ((C.face f).corners j)
  rw [C.cell.vertices] at hx
  obtain ⟨u, hu⟩ := hx
  change RationalPoint ((C.face f).v j)
  rw [← hu]
  exact beltHex_rational P h eta hv hw u

include h in
theorem beltBody_rational (eta : Scalar P.η) (hv : Coords v) (hw : Coords w) {x : X}
    (hx : x ∈ (flat '' beltBody P (segment ℝ v w)).extremePoints ℝ) : RationalPoint x := by
  rw [← beltHex_body P h, HexCell.vertices] at hx
  obtain ⟨u, rfl⟩ := hx
  exact beltHex_rational P h eta hv hw u

theorem beltHex_rationalize (hv : Coords v) (hw : Coords w) (u : Corner) :
    RationalPoint ((beltHex P.rationalize h).cell.corner u) :=
  beltHex_rational P.rationalize h P.rationalize_eta hv hw u

#print axioms beltProfile_rational
#print axioms beltEnd_rational
#print axioms beltHex_rational
#print axioms beltHex_rational_iff
#print axioms beltHex_vertex_rational
#print axioms beltBody_rational
#print axioms beltHex_rationalize

end PolyHex.Reflection
