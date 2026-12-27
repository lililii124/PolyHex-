import InitialGrid
import CleanGrid
import RecoverFacets

/-!
# Termination of boundary cleanup

It suffices to remove a single unwanted boundary vertex, keeping the
prescribed traces. The number of tetrahedra need not decrease.
-/

namespace PolyHex.Prescribed.Refined
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

def Drops (t : Refined Q diag T) (v : X) : Prop :=
  ∃ U, ∃ r : Refined Q diag U, r.Extra ⊆ t.Extra \ {v} ∧ (t.Rational → r.Rational)

/-- Reindex an arbitrary finite collection. A replacement may add new vertices
    in the interior of the solid and reuse old boundary vertices other than v. -/
theorem reindex_with {I : Type} [Finite I] (t : Refined Q diag T) (v : X)
    (w : I → Fin 4 → X) (ind : ∀ i, AffineIndependent ℝ (w i))
    (inj : Function.Injective (fun i => Tet (w i)))
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ Tet (w i))
    (meet : ∀ i j, IsExtreme ℝ (Tet (w i)) (Tet (w i) ∩ Tet (w j)))
    (trace : ∀ i j, IsExtreme ℝ (Tet (w i)) (Tet (w i) ∩ Q.triangle diag j))
    (old : ∀ i a, w i a ∈ frontier K → (∃ j b, t.vertices j b = w i a) ∧ w i a ≠ v)
    (rat : t.Rational → ∀ i a, RationalPoint (w i a)) :
    ∃ U, ∃ r : Refined Q diag U, r.Extra ⊆ t.Extra \ {v} ∧ (t.Rational → r.Rational) ∧
      ∀ E, (∃ j, Tet (r.vertices j) = E) ↔ ∃ i, Tet (w i) = E := by
  obtain ⟨U,⟨e⟩⟩ := Finite.exists_equiv_fin I
  have cov (x) : x ∈ K ↔ ∃ i, x ∈ Tet ((w ∘ e.symm) i) := by
    rw [cover]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,by simp only [Function.comp_apply,Equiv.symm_apply_apply]; exact hi⟩
    · rintro ⟨i,h⟩
      exact ⟨e.symm i,h⟩
  refine ⟨U,⟨w ∘ e.symm,fun _ => ind _,inj.comp e.symm.injective,cov,
    fun _ _ => meet _ _,fun _ j => trace _ j⟩,?_,fun r _ _ => rat r _ _,?_⟩
  · rintro x ⟨i,a,rfl,hk,fresh⟩
    obtain ⟨⟨j,b,he⟩,ne⟩ := old (e.symm i) a hk
    exact ⟨⟨j,b,he,hk,fresh⟩,ne⟩
  · intro E
    change (∃ j, Tet (w (e.symm j)) = E) ↔ _
    exact ⟨fun ⟨j,h⟩ => ⟨e.symm j,h⟩,fun ⟨i,h⟩ =>
      ⟨e i,by rw [e.symm_apply_apply]; exact h⟩⟩

theorem reindex {I : Type} [Finite I] (t : Refined Q diag T) (v : X)
    (w : I → Fin 4 → X) (ind : ∀ i, AffineIndependent ℝ (w i))
    (inj : Function.Injective (fun i => Tet (w i)))
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ Tet (w i))
    (meet : ∀ i j, IsExtreme ℝ (Tet (w i)) (Tet (w i) ∩ Tet (w j)))
    (trace : ∀ i j, IsExtreme ℝ (Tet (w i)) (Tet (w i) ∩ Q.triangle diag j))
    (old : ∀ i a, w i a ∈ frontier K → (∃ j b, t.vertices j b = w i a) ∧ w i a ≠ v)
    (rat : t.Rational → ∀ i a, RationalPoint (w i a)) : t.Drops v := by
  obtain ⟨U,r,sub,rat',_⟩ := t.reindex_with v w ind inj cover meet trace old rat
  exact ⟨U,r,sub,rat'⟩

/-- Induct on the geometric set of excess vertices. No input bound on
    the valence of a vertex or on the size of its replacement is needed. -/
theorem terminate (d : Domain K)
    (step : ∀ {U} (s : Refined Q diag U), s.Extra.Nonempty → ∃ v ∈ s.Extra, s.Drops v)
    (t : Refined Q diag T) :
    ∃ U, ∃ r : Compatible Q diag U, t.Rational → r.Rational := by
  generalize hn : t.Extra.ncard = n
  induction n using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases t.Extra.eq_empty_or_nonempty with empty | ne
    · exact ⟨T,t.compatible d (t.clean_of_empty empty),fun r => r⟩
    obtain ⟨v,hv,U,s,sub,rat⟩ := step t ne
    have strict : s.Extra ⊂ t.Extra :=
      ⟨sub.trans diff_subset,fun h => (sub (h hv)).2 rfl⟩
    have lt := Set.ncard_lt_ncard strict t.finite_extra
    rw [hn] at lt
    obtain ⟨V,u,ru⟩ := ih _ lt s rfl
    exact ⟨V,u,ru ∘ rat⟩

theorem cleanup (d : Domain K)
    (step : ∀ {U} (s : Refined Q diag U), s.Extra.Nonempty → ∃ v ∈ s.Extra, s.Drops v) :
    ∃ U, ∃ r : Compatible Q diag U, Q.Rational → r.Rational := by
  obtain ⟨_,t,rat⟩ := initial d Q diag
  obtain ⟨V,u,ru⟩ := terminate d step t
  exact ⟨V,u,ru ∘ rat⟩

#print axioms reindex_with
#print axioms reindex
#print axioms terminate
#print axioms cleanup

end PolyHex.Prescribed.Refined
