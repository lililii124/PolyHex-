import CompatibleRefinement

/-!
# Rationalizing a fixed-size compatible triangulation one vertex at a time

The induction runs over the finitely many tetrahedron corner slots.
A move can change several slots. Every previously rational slot stays
rational, and all occurrences of the selected point become rational.
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Compatible Q diag T) (d : Domain K) (hq : Q.Rational)

include hq in
theorem rational_at_skin (i j) (hit : t.vertices i j ∈ frontier K) :
    RationalPoint (t.vertices i j) := by
  obtain ⟨a,ha⟩ := (Q.triangle_skin diag _).mp hit
  obtain ⟨k,eq⟩ := t.vertex_on_triangle i j a ha
  exact eq ▸ half_rational Q hq a.1 (diag a.1) a.2 k

include d hq in
theorem irrational_inside (i j) (irr : ¬ RationalPoint (t.vertices i j)) :
    t.vertices i j ∈ interior K := by
  have mem : t.vertices i j ∈ K :=
    (t.cover _).mpr ⟨i,subset_convexHull ℝ _ (mem_range_self j)⟩
  by_contra out
  exact irr (t.rational_at_skin hq i j
    ⟨d.compact.isClosed.closure_eq.symm.subset mem,out⟩)

variable (step : ∀ (w : Compatible Q diag T) (v : X), v ∈ interior K →
    (∃ i, v ∈ range (w.vertices i)) → ∃ w' : Compatible Q diag T, ∀ i j,
      (w'.vertices i j = w.vertices i j ∧ w.vertices i j ≠ v) ∨ RationalPoint (w'.vertices i j))

include t d hq step in
theorem rationalize_slots (S : Finset (Fin T × Fin 4)) :
    ∃ w : Compatible Q diag T, ∀ a ∈ S, RationalPoint (w.vertices a.1 a.2) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨t,by simp⟩
  | @insert a S _ ih =>
    obtain ⟨w,r⟩ := ih
    by_cases good : RationalPoint (w.vertices a.1 a.2)
    · refine ⟨w,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|h
      · exact good
      · exact r _ h
    obtain ⟨w',changed⟩ := step w _ (w.irrational_inside d hq a.1 a.2 good)
      ⟨a.1,mem_range_self a.2⟩
    refine ⟨w',?_⟩
    intro b hb
    rcases changed b.1 b.2 with ⟨same,other⟩|rat
    · rcases Finset.mem_insert.mp hb with rfl|h
      · exact (other rfl).elim
      · rw [same]
        exact r _ h
    exact rat

include t d hq step in
theorem rational_moves : ∃ w : Compatible Q diag T, w.Rational := by
  obtain ⟨w,r⟩ := t.rationalize_slots d hq step Finset.univ
  exact ⟨w,fun i j => r (i,j) (Finset.mem_univ _)⟩

#print axioms rational_at_skin
#print axioms irrational_inside
#print axioms rationalize_slots
#print axioms rational_moves
end PolyHex.Prescribed.Compatible
