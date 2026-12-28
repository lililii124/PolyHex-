import FaceDuality

namespace PolyHex.Topp
open Finset
open scoped Classical
variable {I F : Type} [Fintype F]

noncomputable def packet (P : F → Prop) (v : F → F2) : F → F2 :=
  fun f => if P f then v f else 0

noncomputable def onCell (a b : F → I) (w : F → F2) (i : I) : F2 :=
  ∑ f, if a f = i ∨ b f = i then w f else 0

/-- Free rows are carried by auxiliary variables and disappear from any obstruction. -/
theorem patchPotential (a b : F → I) (ne : ∀ f, a f ≠ b f)
    (P : F → Prop) (v : F → F2)
    (test : ∀ z : F → F2, (∀ f, ¬ P f → z f = 0) →
      (∀ i, onCell a b z i = 0) → ∑ f, z f * v f = 0) :
    ∃ l : I → F2, ∀ f, P f → l (b f) - l (a f) = v f := by
  let A : ((I → F2) × (F → F2)) →ₗ[F2] (F → F2) :=
    { toFun := fun p f => p.1 (b f) - p.1 (a f) + if P f then 0 else p.2 f
      map_add' := by
        intro p q
        ext f
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        split <;> abel
      map_smul' := by
        intro c p
        ext f
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
        split <;> simp [mul_add, mul_sub] }
  suffices h : ∃ p, A p = v by
    obtain ⟨p,hp⟩ := h
    refine ⟨p.1, fun f hf => ?_⟩
    simpa [A,hf] using congrFun hp f
  apply solve_system
  intro z van
  apply test z
  · intro f hf
    have eq := van (0, fun t => if t = f then 1 else 0)
    rw [sum_eq_single f] at eq
    · simpa [A,hf] using eq
    · intro g _ h
      simp [A,h]
    · simp
  · intro i
    have eq := van (fun j => if j = i then 1 else 0, 0)
    refine Eq.trans (b := ∑ f, z f * A (fun j => if j = i then 1 else 0, 0) f) ?_ eq
    apply sum_congr rfl
    intro f _
    by_cases e : a f = i
    · have d : b f ≠ i := fun h => ne f (e.trans h.symm)
      simp [A,e,d,minus]
    · by_cases d : b f = i <;> simp [A,e,d,minus]

theorem flux [Fintype I] (a b : F → I) (ne : ∀ f, a f ≠ b f)
    (u : I → F2) (w : F → F2) (zero : ∀ i, onCell a b w i = 0) :
    ∑ f, (u (b f) - u (a f)) * w f = 0 := by
  have eq : ∑ i, u i * onCell a b w i = 0 := by simp [zero]
  unfold onCell at eq
  simp_rw [mul_sum] at eq
  rw [sum_comm] at eq
  refine Eq.trans ?_ eq
  apply sum_congr rfl
  intro f _
  have aux (i : I) :
      u i * (if a f = i ∨ b f = i then w f else 0) =
      (if b f = i then u i * w f else 0) + (if a f = i then u i * w f else 0) := by
    by_cases e : a f = i
    · have d : b f ≠ i := fun h => ne f (e.trans h.symm)
      simp [e,d]
    · by_cases d : b f = i <;> simp [e,d]
  simp_rw [aux]
  simp [sum_add_distrib,minus,add_mul]

/-- If the only obstructions are volume boundaries then the prescribed
triangle values can be cancelled by changing interior edge values. -/
theorem solveBoundary [Fintype I] {V : Type} [AddCommGroup V] [Module F2 V]
    (a b : F → I) (ne : ∀ f, a f ≠ b f) (A : V →ₗ[F2] (F → F2))
    (w : F → F2) (zero : ∀ i, onCell a b w i = 0)
    (dual : ∀ z : F → F2, (∀ u, ∑ f, z f * A u f = 0) →
      ∃ l : I → F2, ∀ f, l (b f) - l (a f) = z f) :
    ∃ u, ∀ f, w f + A u f = 0 := by
  suffices s : ∃ u, A u = w by
    obtain ⟨u,h⟩ := s
    exact ⟨u, fun f => by rw [h]; exact twice _⟩
  apply solve_system
  intro z hz
  obtain ⟨l,h⟩ := dual z hz
  simp_rw [← h]
  exact flux a b ne l w zero

#print axioms patchPotential
#print axioms flux
#print axioms solveBoundary
end PolyHex.Topp
