import ActualPaths
import ForestMarks
import PortMarks
import TransportEndpoints

/-!
# Marking the selected faces of the geometric decomposition

First transport marks along the matched incidences of the unsplit
forest. The two possible corners of each selected base edge give the
endpoint choices. The unique intermediate mark then lifts each pair
through the central split while preserving every outer mark.
-/
namespace PolyHex.Prescribed.Peaks.Retained
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  (R : p.Retained s)

structure RouteMarks where
  mark : ∀ d : R.Dart, Mark (R.face d)
  same : ∀ d, (mark (R.track.rev d)).val = (mark d).val
  pair : ∀ i a, PairedMark (mark (R.port i a)) (mark (R.port i (R.mate i a)))
  base : ∀ f, (mark (R.leaf f)).val ∈ Q.edge (Q.face_edge f (s.pick f))
  middle : ∀ i, R.split i → ∀ a, Mark (R.inner i a)
  pass : ∀ i h a, PairedMark (mark (R.port i a)) (middle i h a)
  shared : ∀ i h a, (middle i h (R.mate i a)).val = (middle i h a).val

theorem route_marks : Nonempty R.RouteMarks := by
  let allowed : R.Dart → X → Prop := fun d x =>
    Sum.elim (fun f => x ∈ Q.edge (Q.face_edge f (s.pick f))) (fun _ => True) d.1
  have ends : ∀ d e, R.track.turn d = d → R.track.turn e = e → d ≠ e →
      ∀ g : Mark (R.face d) ≃ Mark (R.face e),
        ∃ x, allowed d x.val ∧ allowed e (g x).val := by
    intro d e hd he _
    obtain ⟨f,rfl⟩ := (R.tip_iff d).mp hd
    obtain ⟨g,rfl⟩ := (R.tip_iff e).mp he
    rw [R.face_leaf,R.face_leaf]
    exact p.endpoints f g (s.pick f) (s.pick g)
  obtain ⟨m,same,turn,accepted⟩ :=
    R.track.coherent_marks R.face R.face_rev R.turn_facets allowed ends
  have pair (i : p.Leftover) (a : R.Next (.inr i)) :
      PairedMark (m (R.port i a)) (m (R.port i (R.mate i a))) :=
    turn _ (R.port_ne i a)
  choose mid good common using fun i h =>
    R.split_marks i h (fun a => m (R.port i a)) (pair i)
  exact ⟨⟨m,same,pair,fun f => accepted _ (R.leaf_turn f),mid,good,common⟩⟩

/-- The endpoint is one of the two original base corners of the selected
    lateral triangle. In particular it is different from the pyramid apex. -/
theorem RouteMarks.base_corner {R : p.Retained s} (M : R.RouteMarks) (f : Fin F) :
    (M.mark (R.leaf f)).val = (Q.quad f).v (s.pick f) ∨
    (M.mark (R.leaf f)).val = (Q.quad f).v (s.pick f+1) := by
  have sub : Q.edge (Q.face_edge f (s.pick f)) ⊆ R.face (R.leaf f) := by
    rw [R.face_leaf,Q.face_edge_eq]
    exact peak_base _ _
  have extreme := inter_extremePoints_subset_extremePoints_of_subset sub
    ⟨M.base f,(M.mark (R.leaf f)).property⟩
  rw [Q.face_edge_eq,← convexHull_pair] at extreme
  have hit := extremePoints_convexHull_subset extreme
  exact hit

#print axioms RouteMarks
#print axioms route_marks
#print axioms RouteMarks.base_corner

end PolyHex.Prescribed.Peaks.Retained
