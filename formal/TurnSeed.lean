import PieceColor

/-!
# The physical starting and exit phases of a pyramid

Both orientations of the fitted base start at the indicated mark and
run around the original quadrilateral. At the other end the selected
quarter turn cancels the aperture phase.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
open Set Cubical Parity Marks
local infixl:65 " ⊕₂ " => addBit
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {f : Fin F} (T : M.TurnChart A f)


open scoped Classical

theorem first_mark (b : Bool) :
    ((T.hex b 0).face 4).v 0 = (M.mark (R.leaf f)).val := by
  have h := (T.C.send 0).trans T.C.mark
  rw [T.source] at h
  rw [T.bottom_vertex,show (0:Fin 4).castSucc = 0 from rfl,Turns.layer_zero]
  exact h

private theorem order_step (i : Fin 4) (b : Bool) (j : Fin 4) :
    ∃ k : Fin 4,
      (Frame.orient i b j.castSucc = k.castSucc ∧
        Frame.orient i b (j+1).castSucc = (k+1).castSucc) ∨
      (Frame.orient i b j.castSucc = (k+1).castSucc ∧
        Frame.orient i b (j+1).castSucc = k.castSucc) := by
  revert i b j
  decide

private theorem base_slot (Q : Grid K F q) (f : Fin F) (a : X) (i : Fin 4) :
    Q.pyramid f a i.castSucc = (Q.quad f).v i := by fin_cases i <;> rfl

theorem first_edge (E : Marking Q) (b : Bool) (j : Fin 4) :
    Marking.edge E (((T.hex b 0).face 4).v j)
      (((T.hex b 0).face 4).v (j+1)) = true := by
  rw [T.first_vertex,T.first_vertex]
  obtain ⟨i,⟨s₁,s₂⟩|⟨s₁,s₂⟩⟩ := order_step (s.pick f) T.orientation j
  · rw [s₁,s₂,base_slot,base_slot,Marking.boundary_one]
  · rw [s₁,s₂,base_slot,base_slot,Marking.symmetric,Marking.boundary_one]

theorem first_phase (E : Marking Q) (b : Bool) (j : Fin 4) :
    Marking.edge E (M.mark (R.leaf f)).val (((T.hex b 0).face 4).v j) = oddCorner j := by
  let v := ((T.hex b 0).face 4).v
  let a := (M.mark (R.leaf f)).val
  let l := Marking.label E a false
  have mem (k) : v k ∈ p.piece R.split (R.owner (R.leaf f)) :=
    T.contained b 0 ((T.hex b 0).face_sub 4 (((T.hex b 0).face 4).corners k).1)
  have ha : a ∈ p.piece R.split (R.owner (R.leaf f)) := by
    unfold a
    rw [← T.first_mark b]
    exact mem 0
  obtain ⟨init,labels⟩ :=
    Marking.on_patch E (p.piece_convex _ _) (p.piece_in _ _) ha false
  have base : l (v 0) = false := (congrArg l (T.first_mark b)).trans init
  have step (k : Fin 4) : l (v (k+1)) = !l (v k) :=
    (by decide : ∀ u v : Bool, u ⊕₂ v = true → v = !u) _ _
      ((labels _ (mem k) _ (mem (k+1))).symm.trans (T.first_edge E b k))
  change l (v j) = _
  have e1 : l (v 1) = true := by rw [show (1:Fin 4) = 0+1 from rfl,step,base]; rfl
  have e2 : l (v 2) = false := by rw [show (2:Fin 4) = 1+1 from rfl,step,e1]; rfl
  have e3 : l (v 3) = true := by rw [show (3:Fin 4) = 2+1 from rfl,step,e2]; rfl
  fin_cases j
  · exact base
  · exact e1
  · exact e2
  · exact e3

variable (O : M.Openings A) {E : Marking Q} (D : M.Phases E)

theorem first_border (b : Bool) (j : Fin 4) :
    O.border D (((T.hex b 0).face 4).v j) =
      Marking.edge E (M.mark (R.leaf f)).val (((T.hex b 0).face 4).v j)
        ⊕₂ false ⊕₂ oddCorner j := by
  have skin := (Q.skin _).mpr ⟨f,(T.first_face b).subset (((T.hex b 0).face 4).corners j).1⟩
  rw [O.border_skin D skin,T.first_phase E b j]
  exact (by decide : ∀ a : Bool, false = a ⊕₂ false ⊕₂ a) _

theorem last_border (j : Fin 4) :
    O.border D (((T.hex (D.pyr f) 3).face 5).v j) =
      Marking.edge E (M.mark (R.leaf f)).val (((T.hex (D.pyr f) 3).face 5).v j)
        ⊕₂ false ⊕₂ oddCorner j := by
  rw [T.last_vertex,O.border_out D (R.leaf f) T.C rfl]
  exact (by decide : ∀ (a b : Bool) (k : Fin 4),
    a ⊕₂ b ⊕₂ oddCorner (if b then k+1 else k) = a ⊕₂ false ⊕₂ oddCorner k) _ _ _

#print axioms first_mark
#print axioms first_edge
#print axioms first_phase
#print axioms first_border
#print axioms last_border
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
