import RouteLinks

/-!
# Exhausting the selected faces of every parent

A step is either across the inherited outer triangle or inside a split
tetrahedron. In the second case the step crosses exactly the inner facet
of the matched pair. A parent without a retained incidence has no steps.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained
variable (R : p.Retained s)

theorem steps_from (d : R.Dart) {v} (h : R.Step (R.owner d) v) :
    v = R.owner (R.track.rev d) ∨
    (R.owner (R.track.turn d) = R.owner d ∧ v = R.owner (R.track.rev (R.track.turn d))) ∨
    (R.owner (R.track.turn d) ≠ R.owner d ∧ v = R.owner (R.track.turn d)) := by
  rcases h with ⟨e,he,rfl⟩|⟨i,a,cut,ha,rfl⟩
  · rcases R.owner_cases he.symm with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨he,rfl⟩)
  · have ne := R.step_ne (Or.inr ⟨i,a,cut,ha,rfl⟩ :
      R.Step (R.owner d) (R.owner (R.port i (R.mate i a))))
    have turn : R.port i (R.mate i a) = R.track.turn d := by
      rcases R.owner_cases ha.symm with eq|eq
      · exact (R.port_turn i a).symm.trans (congrArg R.track.turn eq)
      · have e := (congrArg R.track.turn eq).trans (R.track.paired d)
        exact (ne (congrArg R.owner e.symm)).elim
    exact Or.inr (Or.inr ⟨fun e => ne (e.symm.trans (congrArg R.owner turn.symm)),
      congrArg R.owner turn⟩)

theorem leaf_step (f : Fin F) (v) :
    R.Step (R.owner (R.leaf f)) v ↔ v = R.owner (R.track.rev (R.leaf f)) := by
  constructor
  · intro h
    rcases R.steps_from _ h with eq|⟨_,eq⟩|⟨ne,_⟩
    · exact eq
    · exact eq
    · exact (ne rfl).elim
  · rintro rfl
    exact R.step_rev _

/-- All selected closed triangles of a parent are intersections with its
    selected neighbors in the geometric partition. -/
def Uses (u : p.Part R.split) (S : Set X) :=
  ∃ v, R.Step u v ∧ p.piece R.split u ∩ p.piece R.split v = S

theorem used_facet {u S} (h : R.Uses u S) : Facet (p.piece R.split u) S := by
  obtain ⟨_,step,rfl⟩ := h
  exact R.step_facet step

theorem used_face (d : R.Dart) : R.Uses (R.owner d) (R.face d) :=
  ⟨_,R.step_rev d,R.crossing d⟩

theorem pyramid_face (f : Fin F) (S : Set X) :
    R.Uses (p.part R.split (.inl f) 0) S ↔ S = p.side f (s.pick f) := by
  rw [← R.owner_leaf,← R.face_leaf]
  constructor
  · rintro ⟨v,step,rfl⟩
    rw [(R.leaf_step _ _).mp step,R.crossing]
  · rintro rfl
    exact R.used_face _

theorem split_faces (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) (S : Set X) :
    R.Uses (R.owner (R.port i a)) S ↔ S = R.face (R.port i a) ∨ S = R.inner i a := by
  constructor
  · rintro ⟨v,step,rfl⟩
    rcases R.steps_from _ step with rfl|⟨same,_⟩|⟨_,rfl⟩
    · exact Or.inl (R.crossing _)
    · exact (R.mate_ne i a (R.split_unique h same)).elim
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact R.used_face _
    · exact ⟨_,Or.inr ⟨i,a,h,rfl,rfl⟩,rfl⟩

theorem unsplit_faces (i : p.Leftover) (h : ¬ R.split i) (a : R.Next (.inr i)) (S : Set X) :
    R.Uses (R.owner (R.port i a)) S ↔
      S = R.face (R.port i a) ∨ S = R.face (R.port i (R.mate i a)) := by
  have eq := R.unsplit_pair h (R.mate i a) a
  constructor
  · rintro ⟨v,step,rfl⟩
    rcases R.steps_from _ step with rfl|⟨_,rfl⟩|⟨ne,_⟩
    · exact Or.inl (R.crossing _)
    · exact Or.inr (by rw [← eq]; exact R.crossing _)
    · exact (ne eq).elim
  · rintro (rfl|rfl)
    · exact R.used_face _
    · rw [← eq]
      exact R.used_face _

theorem two_faces (i : p.Leftover) (a : R.Next (.inr i)) :
    ∃ S T, S ≠ T ∧ ∀ W, R.Uses (R.owner (R.port i a)) W ↔ W = S ∨ W = T := by
  by_cases h : R.split i
  · exact ⟨_,_,R.inner_ne i h a,R.split_faces i h a⟩
  · exact ⟨_,_,R.distinct_faces i a,R.unsplit_faces i h a⟩

theorem used_iff (u : p.Part R.split) : (∃ S, R.Uses u S) ↔ ∃ P, R.Visits P u := by
  constructor
  · rintro ⟨_,_,step,_⟩
    obtain ⟨P,hu,_⟩ := R.step_visits step
    exact ⟨P,hu⟩
  · rintro ⟨_,d,_,rfl⟩
    exact ⟨_,R.used_face d⟩

#print axioms steps_from
#print axioms leaf_step
#print axioms used_facet
#print axioms used_face
#print axioms pyramid_face
#print axioms split_faces
#print axioms unsplit_faces
#print axioms two_faces
#print axioms used_iff

end Retained
end PolyHex.Prescribed.Peaks
