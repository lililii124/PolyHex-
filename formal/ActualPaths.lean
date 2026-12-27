import ForestWalk
import RetainedPorts

/-!
# Routes on retained geometric incidences

A dart is a coarse region together with a specific retained neighbor.
Crossing a face reverses the incidence. At a tetrahedron the turn is a
fixed-point-free matching. The only fixed turns are at the pyramids.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained
variable (R : p.Retained s)

noncomputable section

abbrev Dart := Σ i : p.Index, R.Next i

def rev (d : R.Dart) : R.Dart := ⟨d.2.val,d.1,R.symm d.2.property⟩

def changeAt : ∀ i : p.Index, R.Next i → R.Next i
  | .inl _ => id
  | .inr i => R.mate i

def turn (d : R.Dart) : R.Dart := ⟨d.1,R.changeAt d.1 d.2⟩

theorem rev_rev (d : R.Dart) : R.rev (R.rev d) = d := rfl

theorem turn_turn (d : R.Dart) : R.turn (R.turn d) = d := by
  rcases d with ⟨f|i,a⟩
  · rfl
  · exact congrArg (fun a : R.Next (.inr i) => (⟨.inr i,a⟩ : R.Dart)) (R.mate_mate i a)

theorem dart_ext (d e : R.Dart) (h : d.1 = e.1) (k : d.2.val = e.2.val) : d = e := by
  rcases d with ⟨i,a⟩
  rcases e with ⟨j,b⟩
  change i = j at h
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext k : a = b)

def track : Forest.Track R.Dart p.Index where
  src d := d.1
  rev := R.rev
  turn := R.turn
  back := R.rev_rev
  paired := R.turn_turn
  same _ := rfl
  unique := R.dart_ext
  height := R.tree.level s
  step d := R.lengths d.2.property
  lower d e eq hd he := R.dart_ext d e eq
    (((R.down d.2.property hd).symm.trans (congrArg (R.tree.up s) eq)).trans
      (R.down e.2.property he))

def leaf (f : Fin F) : R.Dart :=
  ⟨.inl f,_,(R.leaf_iff f _).mpr rfl⟩

def port (i : p.Leftover) (a : R.Next (.inr i)) : R.Dart := ⟨.inr i,a⟩

theorem leaf_injective : Function.Injective R.leaf :=
  fun _ _ eq => Sum.inl.inj (congrArg Sigma.fst eq)

theorem leaf_turn (f : Fin F) : R.track.turn (R.leaf f) = R.leaf f := rfl

theorem port_turn (i : p.Leftover) (a : R.Next (.inr i)) :
    R.track.turn (R.port i a) = R.port i (R.mate i a) := rfl

theorem port_ne (i : p.Leftover) (a : R.Next (.inr i)) :
    R.track.turn (R.port i a) ≠ R.port i a := by
  intro eq
  exact R.mate_ne i a (Subtype.ext (congrArg (fun d : R.Dart => d.2.val) eq))

theorem dart_cases (d : R.Dart) :
    (∃ f, d = R.leaf f) ∨ ∃ i a, d = R.port i a := by
  rcases d with ⟨f|i,a⟩
  · exact Or.inl ⟨f,R.dart_ext _ _ rfl ((R.leaf_iff f _).mp a.property)⟩
  · exact Or.inr ⟨i,a,rfl⟩

theorem tip_iff (d : R.Dart) : R.track.turn d = d ↔ ∃ f, d = R.leaf f := by
  constructor
  · intro eq
    rcases R.dart_cases d with leaf|⟨i,a,rfl⟩
    · exact leaf
    · exact (R.port_ne i a eq).elim
  · rintro ⟨f,rfl⟩
    exact R.leaf_turn f

def face (d : R.Dart) : Set X := p.region d.1 ∩ p.region d.2.val

theorem face_rev (d : R.Dart) : R.face (R.track.rev d) = R.face d := inter_comm _ _

theorem face_leaf (f : Fin F) : R.face (R.leaf f) = p.side f (s.pick f) :=
  (p.neighbor_spec f (s.pick f)).1

theorem face_port (i : p.Leftover) (a : R.Next (.inr i)) :
    R.face (R.port i a) = opposite (r.vertices i.val) (R.slot i a) :=
  (R.slot_eq i a).symm

theorem distinct_faces (i : p.Leftover) (a : R.Next (.inr i)) :
    R.face (R.port i a) ≠ R.face (R.port i (R.mate i a)) := by
  rw [R.face_port,R.face_port]
  exact fun eq => R.mate_ne i a ((R.slot_injective i
    (opposite_injective (r.independent i.val) eq)).symm)

theorem face_facet (d : R.Dart) : Facet (p.region d.1) (R.face d) :=
  R.facet d.2.property

theorem turn_facets (d : R.Dart) (h : R.track.turn d ≠ d) :
    ∃ v, AffineIndependent ℝ v ∧ Facet (Tet v) (R.face d) ∧
      Facet (Tet v) (R.face (R.track.turn d)) := by
  rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
  · exact (h (R.leaf_turn f)).elim
  · exact ⟨_,r.independent i.val,R.face_facet _,R.face_facet _⟩

#print axioms track
#print axioms rev_rev
#print axioms turn_turn
#print axioms leaf_injective
#print axioms port_ne
#print axioms tip_iff
#print axioms face_rev
#print axioms face_leaf
#print axioms face_port
#print axioms distinct_faces
#print axioms face_facet
#print axioms turn_facets

end
end Retained
end PolyHex.Prescribed.Peaks
