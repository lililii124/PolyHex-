import PieceColor

/-!
# The two end phases of each transported tetrahedral passage

A triangle relation in the actual closed parent changes the point
used as the local origin from the exit mark to the entry mark.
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

theorem bottom_vertex (j : Fin 4) : (P.hex.face 4).v j = P.start.corner j := by
  rw [P.start_corner]
  fin_cases j <;> rfl

theorem top_vertex (j : Fin 4) : (P.hex.face 5).v j = P.finish.corner j := by
  rw [P.finish_corner]
  fin_cases j <;> rfl

theorem start_in : (M.mark (R.port i a)).val ∈ p.piece R.split (R.owner (R.port i a)) :=
  (R.owner_facet _).1.2.2.2.1 (M.mark _).property.1

include P in
theorem end_in : y.val ∈ p.piece R.split (R.owner (R.port i a)) := by
  rw [← P.body]
  exact (opposite_facet P.independent 2).1.2.2.2.1 (P.exit.subset y.property.1)

variable (O : M.Openings A) {E : Marking Q} (D : M.Phases E)

theorem bottom_border (j : Fin 4) :
    O.border D ((P.hex.face 4).v j) =
      Marking.edge E (M.mark (R.port i a)).val ((P.hex.face 4).v j)
        ⊕₂ D.out (R.port i a) ⊕₂ oddCorner j := by
  rw [P.bottom_vertex,O.border_out D (R.port i a) P.start rfl]

def Fits : Prop :=
  ∀ j, O.border D (P.finish.corner j) = Marking.edge E y.val (P.finish.corner j)
    ⊕₂ (D.out (R.port i a) ⊕₂ Marking.edge E (M.mark (R.port i a)).val y.val) ⊕₂ oddCorner j

theorem fits_split {i : p.Leftover} {a : R.Next (.inr i)} (h : R.split i)
    (B : M.Passage A i a (M.middle i h a)) : B.Fits O D :=
  fun j => O.border_in D i h a B.finish j

theorem fits_unsplit {i : p.Leftover} {a : R.Next (.inr i)}
    (B : M.Passage A i a (M.mark (R.port i (R.mate i a)))) : B.Fits O D := by
  intro j
  rw [O.border_out D (R.port i (R.mate i a)) B.finish
    (A.weight_turn (R.port i a)).symm,D.turn]

theorem top_border (fits : P.Fits O D) (j : Fin 4) :
    O.border D ((P.hex.face 5).v j) =
      Marking.edge E (M.mark (R.port i a)).val ((P.hex.face 5).v j)
        ⊕₂ D.out (R.port i a) ⊕₂ oddCorner j := by
  have mem := P.region_sub (P.hex_body.subset
    (P.hex.face_sub 5 ((P.hex.face 5).corners j).1))
  rw [P.top_vertex] at mem ⊢
  have eq := Marking.triangle E (p.piece_convex _ _) (p.piece_in _ _)
    (start_in (M := M) (i := i) (a := a)) P.end_in mem
  unfold Around at eq
  rw [Marking.symmetric E (P.finish.corner j)] at eq
  rw [fits j]
  exact (by decide : ∀ r s t b k : Bool,
    r ⊕₂ s ⊕₂ t = false → s ⊕₂ (b ⊕₂ r) ⊕₂ k = t ⊕₂ b ⊕₂ k) _ _ _ _ _ eq

#print axioms bottom_vertex
#print axioms top_vertex
#print axioms start_in
#print axioms end_in
#print axioms bottom_border
#print axioms Fits
#print axioms fits_split
#print axioms fits_unsplit
#print axioms top_border
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
