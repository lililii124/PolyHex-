import TurnSeed

/-!
# Consistent cap and column labels through a four-band turn

The comparison is confined to pairs of bands in one parent. An
adjacent pair sees the same numbered cap in both orders.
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

variable {x : X} {t u b : Bool} {i j : Fin 4}

theorem stamp_next (h : i.val + 1 = j.val)
    (a : (T.hex b i).Stamp x t) (c : (T.hex b j).Stamp x u) : t = u := by
  have joint : x ∈ T.body b i ∩ T.body b j := ⟨a.mem,c.mem⟩
  obtain ⟨left,right⟩ := T.next_faces b h
  obtain ⟨m,hm,rfl⟩ := a.top (T.cap_disjoint b i) (left.subset joint)
  obtain ⟨n,hn,rfl⟩ := c.bottom (T.cap_disjoint b j) (right.subset joint)
  rw [T.next_vertex b h] at hm
  rw [((T.hex b j).face 4).inj (hm.trans hn.symm)]

theorem stamp_unique (a : (T.hex b i).Stamp x t) (c : (T.hex b j).Stamp x u) : t = u := by
  by_cases eq : i = j
  · subst j
    exact a.unique c (T.cap_disjoint b i)
  by_cases gap : i.val + 1 < j.val ∨ j.val + 1 < i.val
  · exact (disjoint_left.mp (T.apart b gap) a.mem c.mem).elim
  rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by omega) with h|h
  · exact T.stamp_next h a c
  · exact (T.stamp_next h c a).symm

variable (O : M.Openings A) {E : Marking Q} (D : M.Phases E)

theorem stamp_border (a : (T.hex (D.pyr f) i).Stamp x t)
    (hx : x ∈ frontier (p.piece R.split (R.owner (R.leaf f)))) :
    O.border D x = Marking.edge E (M.mark (R.leaf f)).val x ⊕₂ false ⊕₂ t := by
  have hit := (T.trace (D.pyr f) i).subset ⟨a.mem,hx⟩
  split at hit
  next lo =>
    subst i
    obtain ⟨j,rfl,rfl⟩ := a.bottom (T.cap_disjoint _ _) ((T.first_face _).symm.subset hit)
    exact T.first_border O D _ j
  split at hit
  next hi =>
    subst i
    obtain ⟨j,rfl,rfl⟩ := a.top (T.cap_disjoint _ _) ((T.last_face _).symm.subset hit)
    exact T.last_border O D j
  exact hit.elim

def color (x : X) : Bool :=
  Marking.edge E (M.mark (R.leaf f)).val x ⊕₂ false ⊕₂
    decide (∃ k, (T.hex (D.pyr f) k).Stamp x true)

theorem color_stamp (a : (T.hex (D.pyr f) i).Stamp x t) :
    T.color D x = Marking.edge E (M.mark (R.leaf f)).val x ⊕₂ false ⊕₂ t := by
  unfold color
  apply congrArg (addBit _)
  cases t
  · apply decide_eq_false
    rintro ⟨k,c⟩
    exact Bool.false_ne_true (T.stamp_unique a c)
  · exact decide_eq_true ⟨i,a⟩

theorem columns {C : X → Bool} (localEq : O.Local D (R.owner (R.leaf f)) (T.color D) C)
    (k : Fin 4) : Marking.Columns E C
      ((T.hex (D.pyr f) k).face 4).v ((T.hex (D.pyr f) k).face 5).v := by
  have ha := (R.owner_facet (R.leaf f)).1.2.2.2.1 (M.mark (R.leaf f)).property.1
  apply Marking.Columns.of_stamp _ (T.cap_disjoint _ _) (p.piece_convex _ _)
    (p.piece_in _ _) (T.contained _ _) ha false
  intro x t h
  exact localEq.value (T.contained _ _ h.mem) (T.color_stamp D h) (T.stamp_border O D h)

theorem projected_columns {C : X → Bool}
    (localEq : O.Local D (R.owner (R.leaf f)) (T.color D) C) (k : Fin 4) :
    Marking.Columns E C
      (Projection.F T.C.e.toLinearMap ∘ Turns.layer (D.pyr f) k.castSucc)
      (Projection.F T.C.e.toLinearMap ∘ Turns.layer (D.pyr f) k.succ) :=
  (T.columns O D localEq k).congr (T.bottom_vertex _ _) (T.top_vertex _ _)

#print axioms stamp_next
#print axioms stamp_unique
#print axioms stamp_border
#print axioms color
#print axioms color_stamp
#print axioms columns
#print axioms projected_columns
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
