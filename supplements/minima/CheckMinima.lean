import MeshMinima

/-!
# Client checks of the public formula

Expand the three sets of counts and the two cycle conditions. In the
first check each inequality is an inequality of real numbers. The
last check holds separately for every diagonal assignment and size.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical

theorem displayed_formula {K : Set X} {B : Finset Tuple}
    (k : Domain K) (s : Surface K B)
    (faces : B.card % 2 = 0)
    (cycles : ∀ E : Finset (Set X), (∀ e ∈ E, Edge B e) →
      Unordered.EvenDegrees E → Unordered.Bounds K E → E.card % 2 = 0)
    (rat : ∀ v ∈ B, ∀ j, RationalPoint (v j)) :
    ∃ t r q : ℕ,
      IsLeast {n | ∃ d T, Triangulation K B d T ∧ T.card = n} t ∧
      IsLeast {n | ∃ C, Mesh K B C ∧ C.card = n} r ∧
      IsLeast {n | ∃ C, Mesh K B C ∧
        (∀ A ∈ C, ∀ x ∈ A.extremePoints ℝ, RationalPoint x) ∧ C.card = n} q ∧
      (t : ℝ) / 6 ≤ (r : ℝ) ∧ (r : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 385568 * (t : ℝ) := by
  obtain ⟨t,r,q,ht,hr,hq,low,mid,high,_⟩ := minimum_sandwich k s ⟨faces,cycles⟩ rat
  refine ⟨t,r,q,ht,hr,hq,low,?_,?_⟩
  · exact_mod_cast mid
  · exact_mod_cast high

theorem rational_tet_counts {K : Set X} {F q : ℕ}
    (k : Domain K) (Q : Grid K F q) (rat : Q.Rational) (d : Fin F → Bool) (n : ℕ) :
    Nonempty (Compatible Q d n) ↔ ∃ t : Compatible Q d n, t.Rational := by
  constructor
  · rintro ⟨t⟩
    exact t.rational_same_size k rat
  · rintro ⟨t,_⟩
    exact ⟨t⟩

#print axioms displayed_formula
#print axioms rational_tet_counts
end PolyHex.Prescribed.Unnumbered
