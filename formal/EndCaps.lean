import TerminalCap
import TetAssembly
import TurnAssembly

/-!
# End caps of the transported passages

The two distinguished faces of a certified stack are separated by a
support plane. At each end of a passage its first or last cell already
fills the parent locally along the relative interior of the cap.
-/
namespace PolyHex
open Cubical Set Prescribed

namespace HexSupport.Planes
open CubeExample

theorem cap_disjoint {w : Corner → X} (h : Planes w) :
    Disjoint (sideBody w 4) (sideBody w 5) := by
  have off : ∀ j, ¬ On 4 (cycle 5 j) := by decide
  have above : sideBody w 5 ⊆ {x | h.rhs 4 < h.cut 4 x} := by
    apply convexHull_min _ (convex_halfSpace_gt (h.cut 4).isLinear _)
    rintro _ ⟨j,rfl⟩
    exact h.pos _ _ (off j)
  rw [h.side_eq 4]
  exact disjoint_left.mpr (fun _ hx hy => (ne_of_gt (above hy)) hx.2)

#print axioms cap_disjoint
end HexSupport.Planes

theorem Prescribed.SolidHex.terminal (c : SolidHex) (j : Fin 6) {P H : Set X}
    (cp : Convex ℝ P) (inside : c.cell.body ⊆ P) (sub : c.cell.body ⊆ H)
    (bd : (c.face j).body ⊆ frontier P) :
    Disjoint (Assembly.relativeInterior (c.face j).body) (closure (interior P \ H)) :=
  (terminal_cap _ cp c.cell.convex c.full inside (c.face_sub j) bd).mono_right
    (closure_mono (show interior P \ H ⊆ interior P \ c.cell.body from
      fun _ hx => ⟨hx.1,fun h => hx.2 (sub h)⟩))

#print axioms Prescribed.SolidHex.terminal

namespace Prescribed.Peaks.Retained.RouteMarks
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

namespace Passage
variable {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S}
  (P : M.Passage A i a y)

theorem cap_disjoint : Disjoint (P.hex.face 4).body (P.hex.face 5).body := by
  rw [P.hex_entry,P.hex_exit]
  exact P.separate

theorem terminal_first :
    Disjoint (Assembly.relativeInterior (P.hex.face 4).body)
      (closure (interior (p.piece R.split (R.owner (R.port i a))) \ P.hex.cell.body)) := by
  apply P.hex.terminal 4 (p.piece_convex _ _) (P.hex_body.subset.trans P.region_sub)
    (Subset.refl _)
  exact subset_union_left.trans (P.hex_trace.symm.subset.trans inter_subset_right)

theorem terminal_last :
    Disjoint (Assembly.relativeInterior (P.hex.face 5).body)
      (closure (interior (p.piece R.split (R.owner (R.port i a))) \ P.hex.cell.body)) := by
  apply P.hex.terminal 5 (p.piece_convex _ _) (P.hex_body.subset.trans P.region_sub)
    (Subset.refl _)
  exact subset_union_right.trans (P.hex_trace.symm.subset.trans inter_subset_right)

#print axioms cap_disjoint
#print axioms terminal_first
#print axioms terminal_last
end Passage

namespace TurnChart
variable {f : Fin F} (T : M.TurnChart A f)

theorem cap_disjoint (b : Bool) (k : Fin 4) :
    Disjoint ((T.hex b k).face 4).body ((T.hex b k).face 5).body := by
  have h := Classical.choice (Turns.planes b k)
  have sub := Turns.band_sub b k
  rw [T.hex_face,T.hex_face,disjoint_iff_inter_eq_empty,
    ← T.injective_on.image_inter ((h.side_extreme 4).1.trans sub)
      ((h.side_extreme 5).1.trans sub),
    disjoint_iff_inter_eq_empty.mp h.cap_disjoint,image_empty]

theorem terminal_first (b : Bool) :
    Disjoint (Assembly.relativeInterior ((T.hex b 0).face 4).body)
      (closure (interior (p.piece R.split (R.owner (R.leaf f))) \ T.region b)) := by
  apply (T.hex b 0).terminal 4 (p.piece_convex _ _) (T.contained b 0)
    (subset_iUnion (T.body b) 0)
  exact (T.first_face b).subset.trans ((T.start_trace b).symm.subset.trans inter_subset_right)

theorem terminal_last (b : Bool) :
    Disjoint (Assembly.relativeInterior ((T.hex b 3).face 5).body)
      (closure (interior (p.piece R.split (R.owner (R.leaf f))) \ T.region b)) := by
  apply (T.hex b 3).terminal 5 (p.piece_convex _ _) (T.contained b 3)
    (subset_iUnion (T.body b) 3)
  exact (T.last_face b).subset.trans ((T.finish_trace b).symm.subset.trans inter_subset_right)

#print axioms cap_disjoint
#print axioms terminal_first
#print axioms terminal_last
end TurnChart
end Prescribed.Peaks.Retained.RouteMarks
end PolyHex
