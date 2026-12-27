import ChartRational
import ReferenceRational
import ChannelMesh

/-!
# All corners of the installed channels are rational

Both marked tetrahedral passages and both choices of each pyramid
turn are covered. The conclusion applies to every permitted placement
once the path weights and prepared tetrahedra are rational.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S} {f : Fin F}

theorem Passage.rational_corner (P : M.Passage A i a y) (ha : A.Rational) (hr : r.Rational)
    (u : Corner) : RationalPoint (P.hex.cell.corner u) := by
  rw [Passage.hex,SolidHex.map_corner]
  exact (PolyHex.Rational.projective (P.rational_map ha hr)
    (TetPassage.block_rational P.moving u)).2

theorem TurnChart.rational_corner (T : M.TurnChart A f) (ha : A.Rational) (hq : Q.Rational)
    (b : Bool) (k : Fin 4) (u : Corner) :
    RationalPoint ((T.hex b k).cell.corner u) := by
  rw [T.hex_corner]
  refine (PolyHex.Rational.projective (T.rational_map ha hq) ?_).2
  unfold HexSupport.stack
  split <;> exact Turns.Point.rational _ _

namespace Openings
variable {O : M.Openings A} {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}

theorem Placed.rational (h : O.Placed b u B) (ha : A.Rational) (hr : r.Rational) :
    ∀ j v, RationalPoint ((B.hex j).cell.corner v) := by
  cases h with
  | pyramid f T => exact fun j v => T.rational_corner ha hr.grid (b f) j v
  | tetra _ _ P _ _ eq =>
    intro j v
    rw [eq]
    exact P.rational_corner ha hr v
  | idle _ _ num =>
    intro j
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)).elim

def Channels.Rational (N : O.Channels b) : Prop :=
  ∀ j v, RationalPoint ((N.solid j).cell.corner v)

theorem Channels.rational (N : O.Channels b) (ha : A.Rational) (hr : r.Rational) :
    N.Rational :=
  fun j v => (N.placed j.1).rational ha hr j.2 v

#print axioms Placed.rational
#print axioms Channels.Rational
#print axioms Channels.rational
end Openings
#print axioms Passage.rational_corner
#print axioms TurnChart.rational_corner
end PolyHex.Prescribed.Peaks.Retained.RouteMarks
