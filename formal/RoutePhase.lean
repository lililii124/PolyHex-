import ForestPhase
import RouteMarks
import Charts

/-!
# Phases at selected geometric incidences

The phase increment of a turn is the edge value between the two
physical marks. When a degree-four tetrahedron is split, propagation
through its new inner face gives the same phase from either child.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks
open Set Cubical Parity
local infixl:65 " ⊕₂ " => addBit
noncomputable section

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} (M : R.RouteMarks) (E : Marking Q)

structure Phases where
  out : R.Dart → Bool
  rev : ∀ d, out (R.track.rev d) = out d
  turn : ∀ i a, out (R.port i (R.mate i a)) =
    out (R.port i a) ⊕₂ Marking.edge E (M.mark (R.port i a)).val
      (M.mark (R.port i (R.mate i a))).val
  initial : ∀ d, R.track.turn d = d → out d = false ∨ out (R.track.finish d) = false

theorem phases : Nonempty (M.Phases E) := by
  let g := fun d => Marking.edge E (M.mark d).val (M.mark (R.track.turn d)).val
  have symm (d) : g (R.track.turn d) = g d := by
    unfold g
    rw [R.track.paired,Marking.symmetric]
  obtain ⟨φ,rev,turn,initial⟩ := R.track.phases g symm
  exact ⟨⟨φ,rev,fun i a => turn _ (R.port_ne i a),initial⟩⟩

namespace Phases
variable {M E} (D : M.Phases E)

def pyr (f : Fin F) := D.out (R.leaf f)

def inside (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :=
  D.out (R.port i a) ⊕₂ Marking.edge E (M.mark (R.port i a)).val (M.middle i h a).val

theorem inside_same (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :
    D.inside i h (R.mate i a) = D.inside i h a := by
  have sub := p.piece_sub R.split (p.part R.split (.inr i) (R.slot i a))
  rw [p.part_parent] at sub
  have eq := Marking.triangle E (p.convex (.inr i)) (p.region_sub _)
    (M.mark (R.port i a)).property.1.1
    (M.mark (R.port i (R.mate i a))).property.1.1
    (sub (M.middle i h a).property.1.1)
  unfold Around at eq
  rw [Marking.symmetric E (M.middle i h a).val] at eq
  rw [inside,inside,D.turn,M.shared]
  exact (by decide : ∀ x y z b : Bool,
    x ⊕₂ y ⊕₂ z = false → b ⊕₂ x ⊕₂ y = b ⊕₂ z) _ _ _ _ eq

#print axioms inside_same
end Phases

#print axioms phases
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks
