import OpeningPhase

/-!
# Single correction function on the boundaries of all parents

Away from opening corners the function is zero, in particular on the
entire original boundary. It obeys every compatible chart ordering.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical Parity Marks
local infixl:65 " ⊕₂ " => addBit
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  (O : M.Openings A) {E : Marking Q} (D : M.Phases E)


open scoped Classical
def border (x : X) := decide (∃ u v, O.Dye D u v x true)

theorem border_dye {u v : p.Part R.split} {x : X} {b : Bool} (h : O.Dye D u v x b) :
    O.border D x = b := by
  unfold border
  cases b
  · apply decide_eq_false
    rintro ⟨i,j,k⟩
    exact Bool.false_ne_true (h.unique k)
  · exact decide_eq_true ⟨u,v,h⟩

theorem border_skin {x : X} (hx : x ∈ frontier K) : O.border D x = false := by
  unfold border
  apply decide_eq_false
  rintro ⟨i,j,k⟩
  obtain ⟨_,w,hw⟩ := k.window
  exact disjoint_left.mp (O.window_skin w) hw hx

theorem border_out (d : R.Dart) {w : X → ℝ}
    (C : OpeningChart (R.face d) (M.mark d).val w)
    (eq : w = A.weight (R.track.path d)) (j : Fin 4) :
    O.border D (C.corner j) =
      Marking.edge E (M.mark d).val (C.corner j) ⊕₂ D.out d ⊕₂ oddCorner j := by
  obtain ⟨k,hk,e⟩ := C.match_parity (O.outside d) rfl rfl eq j
  exact O.border_dye D (Or.inl ⟨d,k,rfl,rfl,hk,by rw [e]⟩)

theorem border_in (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i))
    (C : M.InChart A i h a) (j : Fin 4) :
    O.border D (C.corner j) =
      Marking.edge E (M.middle i h a).val (C.corner j) ⊕₂ D.inside i h a ⊕₂ oddCorner j := by
  obtain ⟨k,hk,e⟩ := C.match_parity (O.inside i h a) rfl rfl rfl j
  exact O.border_dye D (Or.inr ⟨i,a,h,k,rfl,rfl,hk,by rw [e]⟩)

#print axioms border
#print axioms border_dye
#print axioms border_skin
#print axioms border_out
#print axioms border_in
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
