import ActualPaths
import PortMarks
import ForestPairs

/-!
# Which parent cell carries a retained incidence?

The original vertex is a pyramid or tetrahedron. After the degree-four
splits a retained incidence belongs to a unique child, found by its
outer facet. A degree-two tetrahedron has just one child, namely itself.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained
variable (R : p.Retained s)

noncomputable section

def owner : R.Dart → p.Part R.split
  | ⟨.inl f,_⟩ => p.part R.split (.inl f) 0
  | ⟨.inr i,a⟩ => p.part R.split (.inr i) (R.slot i a)

theorem owner_leaf (f : Fin F) :
    R.owner (R.leaf f) = p.part R.split (.inl f) 0 := rfl

theorem owner_port (i : p.Leftover) (a : R.Next (.inr i)) :
    R.owner (R.port i a) = p.part R.split (.inr i) (R.slot i a) := rfl

theorem owner_parent (d : R.Dart) : (R.owner d).val.1 = d.1 := by
  rcases d with ⟨f|i,a⟩ <;> exact p.part_parent R.split _ _

theorem owner_facet (d : R.Dart) :
    Facet (p.piece R.split (R.owner d)) (R.face d) := by
  rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
  · rw [R.owner_leaf,p.peak_piece,R.face_leaf]
    exact p.side_facet (mem_univ _) _
  · exact R.outer_facet i a

theorem owner_sub (d : R.Dart) :
    p.piece R.split (R.owner d) ⊆ p.region d.1 := by
  have sub := p.piece_sub R.split (R.owner d)
  rwa [R.owner_parent] at sub

theorem crossing (d : R.Dart) :
    p.piece R.split (R.owner d) ∩ p.piece R.split (R.owner (R.track.rev d)) = R.face d := by
  refine Set.Subset.antisymm (inter_subset_inter (R.owner_sub d)
    (R.owner_sub (R.track.rev d))) (subset_inter (R.owner_facet d).1.2.2.2.1 ?_)
  rw [← R.face_rev d]
  exact (R.owner_facet _).1.2.2.2.1

theorem same_source {d e : R.Dart} (h : R.owner d = R.owner e) : d.1 = e.1 :=
  (R.owner_parent d).symm.trans ((congrArg (fun u => u.val.1) h).trans (R.owner_parent e))

theorem owner_distinct (d : R.Dart) : R.owner d ≠ R.owner (R.track.rev d) :=
  fun h => R.ne d.2.property (R.same_source h)

theorem unsplit_pair {i : p.Leftover} (h : ¬ R.split i) (a b : R.Next (.inr i)) :
    R.owner (R.port i a) = R.owner (R.port i b) := by
  apply Subtype.ext
  refine Prod.ext ((R.owner_parent (R.port i a)).trans (R.owner_parent (R.port i b)).symm) ?_
  exact (p.part_zero R.split (i:=.inr i) h (R.slot i a)).trans
    (p.part_zero R.split (i:=.inr i) h (R.slot i b)).symm

theorem split_unique {i : p.Leftover} (h : R.split i) :
    Function.Injective (fun a => R.owner (R.port i a)) := by
  intro a b eq
  apply R.slot_injective i
  exact (p.part_slot R.split (i:=.inr i) h _).symm.trans
    ((congrArg (fun u => u.val.2) eq).trans (p.part_slot R.split (i:=.inr i) h _))

theorem owner_cases {d e : R.Dart} (h : R.owner d = R.owner e) :
    e = d ∨ e = R.track.turn d := by
  have eq := R.same_source h
  rcases d with ⟨i,a⟩
  rcases e with ⟨j,b⟩
  change i = j at eq
  subst j
  rcases i with f|i
  · exact Or.inl (R.dart_ext _ _ rfl (((R.leaf_iff f _).mp b.property).trans
      ((R.leaf_iff f _).mp a.property).symm))
  · by_cases cut : R.split i
    · exact Or.inl (congrArg (R.port i) (R.split_unique cut h).symm)
    · exact (R.two_exhaust cut a b).imp (congrArg (R.port i)) (congrArg (R.port i))

/-- Every piece at a split vertex is used, including the slots that did
    not lead to the parent of that vertex in the original rooted tree. -/
theorem all_children {i : p.Leftover} (h : R.split i) (k : Fin 4) :
    ∃! a : R.Next (.inr i), R.owner (R.port i a) = p.part R.split (.inr i) k := by
  obtain ⟨a,rfl⟩ := (R.all_slots h).surjective k
  exact ⟨a,rfl,fun b hb => R.split_unique h hb⟩

/-- The paths share no parent cell. Boundary intersections of their
    closed geometric supports are allowed. -/
def Visits (P : R.track.Paths) (c : p.Part R.split) : Prop :=
  ∃ d, R.track.path d = P ∧ R.owner d = c

theorem disjoint {P P' : R.track.Paths} {c} (a : R.Visits P c) (b : R.Visits P' c) :
    P = P' := by
  obtain ⟨d,rfl,rfl⟩ := a
  obtain ⟨e,rfl,h⟩ := b
  rcases R.owner_cases h.symm with rfl|rfl
  · rfl
  · exact (R.track.path_turn d).symm

theorem visits_leaf (P : R.track.Paths) (f : Fin F) :
    R.Visits P (p.part R.split (.inl f) 0) ↔ R.track.path (R.leaf f) = P := by
  have a : R.Visits (R.track.path (R.leaf f)) (p.part R.split (.inl f) 0) :=
    ⟨R.leaf f,rfl,rfl⟩
  exact ⟨R.disjoint a,fun h => h ▸ a⟩

#print axioms owner_parent
#print axioms owner_facet
#print axioms owner_sub
#print axioms crossing
#print axioms owner_distinct
#print axioms unsplit_pair
#print axioms split_unique
#print axioms owner_cases
#print axioms all_children
#print axioms disjoint
#print axioms visits_leaf

end
end Retained
end PolyHex.Prescribed.Peaks
