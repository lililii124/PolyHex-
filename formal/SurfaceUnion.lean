import Retile
import StarSurface
import Rim

/-!
# Surface unions with geometric triangle identifiers

Given a finite family of triangles, keep one ordering of the vertices of
each closed triangle. This avoids any disjointness assumptions on labels.
-/
namespace PolyHex.Prescribed.Refined
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable (t : Refined Q diag T) (v : X)

theorem retile_indexed {I : Type} [Finite I]
    (w : I → Fin 3 → X) (ind : ∀ i, AffineIndependent ℝ (w i))
    (cover : ∀ x, x ∈ frontier (t.star v) ↔ ∃ i, x ∈ Tri (w i))
    (meet : ∀ i j, IsExtreme ℝ (Tri (w i)) (Tri (w i) ∩ Tri (w j)))
    (fixed : ∀ i a, t.vertices i a = v → ∃ j, Tri (w j) = opposite (t.vertices i) a)
    (respect : ∀ i j, IsExtreme ℝ (Tri (w i)) (Tri (w i) ∩ Q.triangle diag j))
    (old : ∀ i a, (∃ j b, t.vertices j b = w i a) ∧ w i a ≠ v) :
    ∃ n, ∃ p : t.Retile v n, ∀ E, (∃ i, Tri (p.shell.vertices i) = E) ↔
      ∃ i, Tri (w i) = E := by
  let A := fun i => Tri (w i)
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ↥(range A)
  have rep (i : Fin n) : ∃ j, A j = (e.symm i).val := (e.symm i).property
  choose c hc using rep
  have all (i) : ∃ j, A (c j) = A i := by
    refine ⟨e ⟨A i,i,rfl⟩,?_⟩
    rw [hc,e.symm_apply_apply]
  have inject : Function.Injective (fun j => Tri ((w ∘ c) j)) := by
    intro i j eq
    exact e.symm.injective (Subtype.ext ((hc i).symm.trans (eq.trans (hc j))))
  have cov (x) : x ∈ frontier (t.star v) ↔ ∃ i, x ∈ Tri ((w ∘ c) i) := by
    rw [cover]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := all i
      exact ⟨j,hj.symm.subset hi⟩
    · rintro ⟨i,h⟩
      exact ⟨c i,h⟩
  refine ⟨n,⟨⟨w ∘ c, fun _ => ind _,inject,cov,fun _ _ => meet _ _⟩,?_,
    fun _ j => respect _ j,fun _ a => old _ a⟩,?_⟩
  · intro i a hv
    obtain ⟨j,hj⟩ := fixed i a hv
    obtain ⟨k,hk⟩ := all j
    exact ⟨k,hk.trans hj⟩
  · intro E
    constructor
    · rintro ⟨i,h⟩
      exact ⟨c i,h⟩
    · rintro ⟨i,h⟩
      obtain ⟨j,hj⟩ := all i
      exact ⟨j,hj.trans h⟩

theorem retile_of_union {I : Type} [Finite I]
    (w : I → Fin 3 → X) (ind : ∀ i, AffineIndependent ℝ (w i))
    (cover : ∀ x, x ∈ frontier (t.star v) ↔ ∃ i, x ∈ Tri (w i))
    (meet : ∀ i j, IsExtreme ℝ (Tri (w i)) (Tri (w i) ∩ Tri (w j)))
    (fixed : ∀ i a, t.vertices i a = v → ∃ j, Tri (w j) = opposite (t.vertices i) a)
    (respect : ∀ i j, IsExtreme ℝ (Tri (w i)) (Tri (w i) ∩ Q.triangle diag j))
    (old : ∀ i a, (∃ j b, t.vertices j b = w i a) ∧ w i a ≠ v) :
    ∃ n, Nonempty (t.Retile v n) := by
  obtain ⟨n,p,_⟩ := t.retile_indexed v w ind cover meet fixed respect old
  exact ⟨n,⟨p⟩⟩

/-- Data for just one planar sector of the patch. A nonempty intersection
    of an opposite triangle with the prescribed plane patch is retained
    as a whole face of a new triangle. -/
structure Patch (j : Fin F × Bool) where
  count : ℕ
  vertices : Fin count → Fin 3 → X
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  cover : ∀ x, x ∈ t.star v ∩ Q.triangle diag j ↔ ∃ i, x ∈ Tri (vertices i)
  old : ∀ i, range (vertices i) ⊆ t.rim v
  contact : ∀ i k, IsExtreme ℝ (Tri (vertices i)) (Tri (vertices i) ∩ Tri (vertices k))
  rim : ∀ k a, t.vertices k a = v →
    (opposite (t.vertices k) a ∩ Q.triangle diag j).Nonempty →
    ∃ i, IsExtreme ℝ (Tri (vertices i)) (opposite (t.vertices k) a ∩ Q.triangle diag j)

variable {t v} {j : Fin F × Bool}

theorem Patch.sub (p : t.Patch v j) (i) : Tri (p.vertices i) ⊆ Q.triangle diag j :=
  fun x hx => ((p.cover x).mpr ⟨i,hx⟩).2

#print axioms retile_indexed
#print axioms retile_of_union
#print axioms Patch.sub

end PolyHex.Prescribed.Refined
