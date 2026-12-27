import RoutePieces
import RouteFrames
import RouteLinks

/-!
# Components of the retained routes after splitting degree-four vertices

Crossing a selected facet is a step. A turn stays in the current cell
or uses an internal facet between matched children. Thus each route
is a component for the selected steps and reaches exactly its two
prescribed pyramids.
-/
namespace PolyHex.Prescribed.Peaks.Retained
open Set Relation Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  (R : p.Retained s)

theorem to_finish (d : R.Dart) :
    ReflTransGen R.Step (R.owner d) (R.owner (R.track.finish d)) := by
  refine R.track.walk_induction
    (fun e => ReflTransGen R.Step (R.owner e) (R.owner (R.track.finish e))) ?_ ?_ d
  · intro e h
    rw [R.track.stop e h]
    exact .single (R.step_rev e)
  · intro e h ih
    rw [R.track.next e h]
    refine .head (R.step_rev e) ?_
    rcases R.step_turn (R.track.rev e) with eq|step
    · rw [eq]
      exact ih
    · exact .head step ih

theorem connected {P u v} (a : R.Visits P u) (b : R.Visits P v) :
    ReflTransGen R.Step u v := by
  obtain ⟨d,hd,rfl⟩ := a
  obtain ⟨e,he,rfl⟩ := b
  refine (R.to_finish d).trans (ReflTransGen.symmetric (fun _ _ => R.step_symm) ?_)
  rcases (R.track.path_eq d e).mp (hd.trans he.symm) with eq|eq
  · rw [eq]
    exact R.to_finish e
  · rw [eq]
    exact .head (R.step_rev e) (R.to_finish (R.track.rev e))

theorem visits_step {P u v} (a : R.Visits P u) (h : R.Step u v) : R.Visits P v := by
  obtain ⟨_,hu,hv⟩ := R.step_visits h
  exact (R.disjoint hu a) ▸ hv

theorem visits_reachable {P u v} (a : R.Visits P u) (h : ReflTransGen R.Step u v) :
    R.Visits P v := by
  induction h with
  | refl => exact a
  | tail _ step ih => exact R.visits_step ih step

theorem same_component {P P' u v} (a : R.Visits P u) (b : R.Visits P' v) :
    ReflTransGen R.Step u v ↔ P = P' :=
  ⟨fun h => R.disjoint (R.visits_reachable a h) b,fun eq => R.connected (eq ▸ a) b⟩

theorem leaves_connected (f g : Fin F) :
    ReflTransGen R.Step (p.part R.split (.inl f) 0) (p.part R.split (.inl g) 0) ↔
      f = g ∨ f = R.partner g :=
  (R.same_component ((R.visits_leaf _ f).mpr rfl) ((R.visits_leaf _ g).mpr rfl)).trans
    (R.leaf_path_iff f g)

#print axioms to_finish
#print axioms connected
#print axioms visits_step
#print axioms visits_reachable
#print axioms same_component
#print axioms leaves_connected

end PolyHex.Prescribed.Peaks.Retained
