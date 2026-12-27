import TetBatch
import TurnBatch
import BatchContacts
import Residue

/-!
# Simultaneously installing the frusta

The witness records the actual projective chart used at each parent.
Either pyramid turn is permitted here. Choosing the turn to agree
with the later coloring is a separate task.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

inductive Placed (b : Fin F → Bool) : (u : p.Part R.split) → O.Batch u → Prop where
  | pyramid (f : Fin F) (T : M.TurnChart A f) :
      Placed b (R.owner (R.leaf f)) (O.turnBatch T (b f))
  | tetra (i : p.Leftover) (a : R.Next (.inr i)) {S : Set X} {y : Mark S}
      (P : M.Passage A i a y) (B : O.Batch (R.owner (R.port i a)))
      (num : B.size = 1) (cell : ∀ j, B.hex j = P.hex) :
      Placed b (R.owner (R.port i a)) B
  | idle (u) (B : O.Batch u) (num : B.size = 0) : Placed b u B

structure Channels (b : Fin F → Bool) where
  batch : ∀ u, O.Batch u
  placed : ∀ u, O.Placed b u (batch u)

variable (b : Fin F → Bool)

theorem place_tet (i : p.Leftover) (a : R.Next (.inr i)) :
    ∃ B, O.Placed b (R.owner (R.port i a)) B := by
  obtain ⟨_,_,P,_,_,_,hp⟩ := O.stage_passage i a
  have eq := P.hex_body.trans hp
  let B : O.Batch (R.owner (R.port i a)) := {
    size := 1
    hex := fun _ => P.hex
    small := by decide
    inside := fun _ => eq.subset.trans (O.stage_sub i a)
    distinct := fun _ _ _ => Subsingleton.elim _ _
    meet := by
      intro j k
      change IsExtreme ℝ P.hex.cell.body (P.hex.cell.body ∩ P.hex.cell.body)
      rw [inter_self]
    contact := fun _ => O.stage_contact i a eq
    base := fun _ h => (Sum.inl_ne_inr (R.same_source h)).elim
    portal := by
      intro v hv
      obtain ⟨C,tr,fac⟩ := O.stage_portal i a hv
      exact ⟨0,C,tr,eq.symm ▸ fac⟩
    used := fun _ => ⟨R.port i a,rfl⟩ }
  exact ⟨B,.tetra i a P B rfl (fun _ => rfl)⟩

theorem place (u : p.Part R.split) : ∃ B, O.Placed b u B := by
  by_cases used : ∃ d, R.owner d = u
  · obtain ⟨d,rfl⟩ := used
    rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
    · obtain ⟨T⟩ := M.turn_chart A f
      exact ⟨_,.pyramid f T⟩
    · exact O.place_tet b i a
  · have isolated : ∀ v, ¬ R.Step u v := by
      intro v step
      obtain ⟨_,⟨d,_,h⟩,_⟩ := R.step_visits step
      exact used ⟨d,h⟩
    let B : O.Batch u := {
      size := 0
      hex := Fin.elim0
      small := Nat.zero_le _
      inside := fun j => j.elim0
      distinct := fun j => j.elim0
      meet := fun j => j.elim0
      contact := fun j => j.elim0
      base := fun f h => (used ⟨R.leaf f,h⟩).elim
      portal := fun v h => (isolated v h).elim
      used := fun j => j.elim0 }
    exact ⟨B,.idle u B rfl⟩

theorem install : Nonempty (O.Channels b) := by
  choose B h using O.place b
  exact ⟨⟨B,h⟩⟩

namespace Batch
variable {O} {u : p.Part R.split} (B : O.Batch u)

theorem active : 0 < B.size ↔ ∃ d, R.owner d = u := by
  constructor
  · intro h
    exact B.used ⟨0,h⟩
  · rintro ⟨d,rfl⟩
    obtain ⟨i,_⟩ := B.portal _ (R.step_rev d)
    exact Nat.zero_lt_of_lt i.isLt

def mesh : Mesh B.support (Fin B.size) where
  cell i := (B.hex i).cell
  cover _ := mem_iUnion
  meet := B.meet

theorem regular : FacetGeometry.Regular B.mesh :=
  ⟨fun i => (B.hex i).full,B.distinct⟩

theorem window {v W} (a : O.Window u v W) :
    ∃ i, Facet (B.hex i).cell.body W := by
  obtain ⟨i,C,tr,fac⟩ := B.portal v (O.window_step a)
  have eq := O.window_unique (W:=C none) ⟨C,tr,rfl⟩ a
  exact ⟨i,eq ▸ fac⟩

#print axioms active
#print axioms mesh
#print axioms regular
#print axioms window
end Batch

#print axioms Placed
#print axioms Channels
#print axioms place_tet
#print axioms place
#print axioms install

end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
