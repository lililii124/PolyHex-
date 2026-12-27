import TetSeed

/-!
# Color all columns of one transported tetrahedral passage

The singular marking is evaluated at actual vertices. Every point of
an open column can receive the odd label in this parent chart.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
open Set Cubical Parity Marks
local infixl:65 " ⊕₂ " => addBit
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S}
  (P : M.Passage A i a y)


open scoped Classical

variable (O : M.Openings A) {E : Marking Q} (D : M.Phases E)

theorem stamp_border (fits : P.Fits O D) {x : X} {b : Bool} (st : P.hex.Stamp x b)
    (hx : x ∈ frontier (p.piece R.split (R.owner (R.port i a)))) :
    O.border D x =
      Marking.edge E (M.mark (R.port i a)).val x ⊕₂ D.out (R.port i a) ⊕₂ b := by
  rcases P.hex_trace.subset ⟨st.mem,hx⟩ with lo|hi
  · obtain ⟨j,rfl,rfl⟩ := st.bottom P.cap_disjoint lo
    exact P.bottom_border O D j
  · obtain ⟨j,rfl,rfl⟩ := st.top P.cap_disjoint hi
    exact P.top_border O D fits j

def color (x : X) :=
  Marking.edge E (M.mark (R.port i a)).val x ⊕₂ D.out (R.port i a) ⊕₂
    decide (P.hex.Stamp x true)

theorem color_stamp {x : X} {b : Bool} (st : P.hex.Stamp x b) :
    P.color D x =
      Marking.edge E (M.mark (R.port i a)).val x ⊕₂ D.out (R.port i a) ⊕₂ b := by
  unfold color
  apply congrArg (addBit _)
  cases b
  · exact decide_eq_false (fun k => Bool.false_ne_true (st.unique k P.cap_disjoint))
  · exact decide_eq_true st

theorem columns (fits : P.Fits O D) {C : X → Bool}
    (localEq : O.Local D (R.owner (R.port i a)) (P.color D) C) :
    Marking.Columns E C (P.hex.face 4).v (P.hex.face 5).v := by
  have body := P.hex_body.subset.trans P.region_sub
  apply Marking.Columns.of_stamp _ P.cap_disjoint (p.piece_convex _ _)
    (p.piece_in _ _) body (start_in (M := M) (i := i) (a := a)) (D.out (R.port i a))
  intro x t h
  exact localEq.value (body h.mem) (P.color_stamp D h) (P.stamp_border O D fits h)

theorem projected_columns (fits : P.Fits O D) {C : X → Bool}
    (localEq : O.Local D (R.owner (R.port i a)) (P.color D) C) :
    Marking.Columns E C
      (Projection.F P.e.toLinearMap ∘ Aperture.corner (TetPassage.entry P.moving))
      (Projection.F P.e.toLinearMap ∘ Aperture.corner (TetPassage.exit P.moving)) :=
  (P.columns O D fits localEq).congr
    (fun j => (P.bottom_vertex j).trans (P.start_corner j))
    (fun j => (P.top_vertex j).trans (P.finish_corner j))

#print axioms stamp_border
#print axioms color
#print axioms color_stamp
#print axioms columns
#print axioms projected_columns
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
