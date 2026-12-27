import MirrorBandFrustum
import MirrorBandReferences
import TurnColor
import TetColor

/-!
# One physical frustum for each selected passage and turn band

Both the coloring and the residual tetrahedra will use these same
charts. Face four is the entry and face five is the exit.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

namespace Passage
variable {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S}
  (P : M.Passage A i a y)

theorem frustum_pos : Projection.PositiveOn P.e.toLinearMap
    (hull (Aperture.corner (TetPassage.entry P.moving))
      (Aperture.corner (TetPassage.exit P.moving))) := by
  rw [tet_hull]
  exact P.region_pos

def frustum : Frustum := (tetData P.moving).place P.e P.frustum_pos

theorem frustum_body : hull P.frustum.x P.frustum.y = P.hex.cell.body := by
  rw [frustum,ColumnData.place_body,tet_hull,P.hex_body]
  rfl

theorem frustum_x : P.frustum.x = (P.hex.face 4).v :=
  funext fun j => (P.start_corner j).symm.trans (P.bottom_vertex j).symm

theorem frustum_y : P.frustum.y = (P.hex.face 5).v :=
  funext fun j => (P.finish_corner j).symm.trans (P.top_vertex j).symm

#print axioms frustum_pos
#print axioms frustum
#print axioms frustum_body
#print axioms frustum_x
#print axioms frustum_y
end Passage

namespace TurnChart
variable {f : Fin F} (T : M.TurnChart A f) (b : Bool) (k : Fin 4)

theorem frustum_pos : Projection.PositiveOn T.C.e.toLinearMap
    (hull (Turns.layer b k.castSucc) (Turns.layer b k.succ)) := by
  rw [turn_hull]
  exact T.band_positive b k

def frustum : Frustum := (turnData b k).place T.C.e (T.frustum_pos b k)

theorem frustum_body : hull (T.frustum b k).x (T.frustum b k).y = (T.hex b k).cell.body := by
  rw [frustum,ColumnData.place_body,turn_hull]
  rfl

theorem frustum_x : (T.frustum b k).x = ((T.hex b k).face 4).v :=
  (funext (T.bottom_vertex b k)).symm

theorem frustum_y : (T.frustum b k).y = ((T.hex b k).face 5).v :=
  (funext (T.top_vertex b k)).symm

#print axioms frustum_pos
#print axioms frustum
#print axioms frustum_body
#print axioms frustum_x
#print axioms frustum_y
end TurnChart
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks
