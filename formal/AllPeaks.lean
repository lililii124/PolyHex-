import ConePreservation
import PyramidStep

/-!
# One interior apex per prescribed quadrilateral

Process an arbitrary finite subset of the faces. A diagonal midpoint never
lies in a cone already installed on a different face. These cones therefore
survive, and the next apex is new. The estimate accepts any weight whose
increase in one step is bounded uniformly.
-/

namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {r : Compatible Q diag U}
  {A : Set (Fin F)} {z : Fin F → X} {f : Fin F} {v : X}

namespace PyramidStep
variable (p : PyramidStep t f v r)

include p in
theorem preserves (prev : Peaks t A z) (hf : f ∉ A) (g : Fin F) (hg : g ∈ A) (b : Bool) :
    r.Has (peak (z g) (Q.triangle diag (g,b))) ∧
      v ∉ peak (z g) (Q.triangle diag (g,b)) := by
  obtain ⟨i,ei⟩ := prev.base g hg b
  have ne : g ≠ f := fun eq => hf (eq ▸ hg)
  have miss := t.cone_misses i (g,b) f (prev.inside g hg) ei ne
  rw [← ei]
  exact ⟨p.keep i miss,p.fresh i miss⟩

include p in
theorem advance (prev : Peaks t A z) (hf : f ∉ A) :
    Peaks r (insert f A) (Function.update z f v) := by
  have eq (g : Fin F) (hg : g ∈ A) : Function.update z f v g = z g :=
    Function.update_noteq (show g ≠ f from fun e => hf (e ▸ hg)) v z
  have new (g : Fin F) (hg : g ∈ A) : v ≠ z g := by
    intro same
    apply (p.preserves prev hf g hg false).2
    rw [same]
    exact subset_convexHull ℝ _ (mem_insert _ _)
  constructor
  · rintro g (e|hg)
    · rw [e,Function.update_same]
      exact p.inside
    · rw [eq g hg]
      exact prev.inside g hg
  · rintro g (e|hg)
    · rw [e,Function.update_same]
      exact p.rational
    · rw [eq g hg]
      exact prev.rational g hg
  · rintro a (ha|ha) b (hb|hb) same
    · exact ha.trans hb.symm
    · rw [ha,Function.update_same,eq b hb] at same
      exact (new b hb same).elim
    · rw [hb,Function.update_same,eq a ha] at same
      exact (new a ha same.symm).elim
    · rw [eq a ha,eq b hb] at same
      exact prev.distinct ha hb same
  · rintro g (e|hg) b
    · rw [e,Function.update_same]
      exact p.base b
    · rw [eq g hg]
      exact (p.preserves prev hf g hg b).1

end PyramidStep

theorem peaks_on (step : PyramidSteps) (w : ∀ {n}, Compatible Q diag n → ℕ)
    (inc : ℕ) (bound : ∀ {T U} {t : Compatible Q diag T} {r : Compatible Q diag U} {f z},
      PyramidStep t f z r → w r ≤ w t + inc)
    (d : Domain K) (t : Compatible Q diag T) (S : Finset (Fin F)) :
    ∃ U, ∃ r : Compatible Q diag U, ∃ z, Peaks r ↑S z ∧
      (Q.Rational → t.Rational → r.Rational) ∧ w r ≤ w t + inc*S.card := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨T,t,fun _ => 0,?_,fun _ h => h,by simp⟩
    rw [Finset.coe_empty]
    exact ⟨fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim,fun _ h => h.elim⟩
  | @insert f S fresh ih =>
    obtain ⟨U,r,z,prev,rat,le⟩ := ih
    obtain ⟨V,v,u,p⟩ := step d r f
    rw [Finset.coe_insert,Finset.card_insert_of_not_mem fresh]
    refine ⟨V,u,_,p.advance prev fresh,fun q h => p.inherits q (rat q h),?_⟩
    rw [Nat.mul_succ,← Nat.add_assoc]
    exact (bound p).trans (Nat.add_le_add_right le inc)

theorem all_peaks_aux (step : PyramidSteps) (w : ∀ {n}, Compatible Q diag n → ℕ)
    (inc : ℕ) (bound : ∀ {T U} {t : Compatible Q diag T} {r : Compatible Q diag U} {f z},
      PyramidStep t f z r → w r ≤ w t + inc)
    (d : Domain K) (t : Compatible Q diag T) :
    ∃ U, ∃ r : Compatible Q diag U, ∃ z, Peaks r Set.univ z ∧
      (Q.Rational → t.Rational → r.Rational) ∧ w r ≤ w t + inc*F := by
  simpa only [Finset.coe_univ,Finset.card_univ,Fintype.card_fin] using
    peaks_on step w inc bound d t Finset.univ

#print axioms PyramidStep.preserves
#print axioms PyramidStep.advance
#print axioms peaks_on
#print axioms all_peaks_aux

end PolyHex.Prescribed
