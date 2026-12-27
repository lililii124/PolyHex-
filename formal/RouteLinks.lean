import RoutePieces

/-! # Selected adjacencies of the actual parent cells -/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained
variable (R : p.Retained s)


def Step (u v : p.Part R.split) : Prop :=
  (∃ d, R.owner d = u ∧ R.owner (R.track.rev d) = v) ∨
  ∃ (i : p.Leftover) (a : R.Next (.inr i)), R.split i ∧ R.owner (R.port i a) = u ∧
    R.owner (R.port i (R.mate i a)) = v

theorem step_rev (d : R.Dart) :
    R.Step (R.owner d) (R.owner (R.track.rev d)) := Or.inl ⟨d,rfl,rfl⟩

theorem step_symm {u v} (h : R.Step u v) : R.Step v u := by
  rcases h with ⟨d,rfl,rfl⟩|⟨i,a,hs,rfl,rfl⟩
  · exact R.step_rev (R.track.rev d)
  · exact Or.inr ⟨i,R.mate i a,hs,rfl,by rw [R.mate_mate]⟩

theorem step_turn (d : R.Dart) :
    R.owner d = R.owner (R.track.turn d) ∨ R.Step (R.owner d) (R.owner (R.track.turn d)) := by
  rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
  · exact Or.inl rfl
  · by_cases h : R.split i
    · exact Or.inr (Or.inr ⟨i,a,h,rfl,rfl⟩)
    · exact Or.inl (R.unsplit_pair h a (R.mate i a))

theorem step_ne {u v} (h : R.Step u v) : u ≠ v := by
  rcases h with ⟨d,rfl,rfl⟩|⟨i,a,hs,rfl,rfl⟩
  · exact R.owner_distinct d
  · exact (R.split_unique hs).ne (R.mate_ne i a).symm

theorem step_facet {u v} (h : R.Step u v) :
    Facet (p.piece R.split u) (p.piece R.split u ∩ p.piece R.split v) := by
  rcases h with ⟨d,rfl,rfl⟩|⟨i,a,hs,rfl,rfl⟩
  · rw [R.crossing]
    exact R.owner_facet d
  · exact (R.inner_facets i hs a).1

theorem step_visits {u v} (h : R.Step u v) :
    ∃ P, R.Visits P u ∧ R.Visits P v := by
  rcases h with ⟨d,rfl,rfl⟩|⟨i,a,_,rfl,rfl⟩
  · exact ⟨_,⟨d,rfl,rfl⟩,_,R.track.path_rev d,rfl⟩
  · exact ⟨_,⟨R.port i a,rfl,rfl⟩,_,R.track.path_turn (R.port i a),rfl⟩

#print axioms step_rev
#print axioms step_symm
#print axioms step_turn
#print axioms step_ne
#print axioms step_facet
#print axioms step_visits

end Retained
end PolyHex.Prescribed.Peaks
