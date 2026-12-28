import ToppOwners
import ToppTarget

namespace PolyHex.Topp
open Set Prescribed Cubical

private noncomputable def triFrame (S : Set X) : Fin 3 → X := by
  classical
  exact if h : ∃ t, AffineIndependent ℝ t ∧ Tri t = S then h.choose else fun _ => 0

noncomputable def rim (u : Set X → Bit) (S : Set X) : Bit :=
  let v := triFrame S
  u (segment ℝ (v 0) (v 1)) + u (segment ℝ (v 1) (v 2)) + u (segment ℝ (v 2) (v 0))

theorem rim_linear (S : Set X) :
    IsLinearMap Bit (fun u : Set X → Bit => rim u S) := by
  refine ⟨?_,?_⟩
  · intro a b
    simp only [rim,Pi.add_apply]
    abel
  · intro c a
    simp only [rim,Pi.smul_apply,smul_add]

private theorem triFrame_range {v : Fin 3 → X} (ind : AffineIndependent ℝ v) :
    range (triFrame (Tri v)) = range v := by
  have ex : ∃ t, AffineIndependent ℝ t ∧ Tri t = Tri v := ⟨v,ind,rfl⟩
  rw [triFrame,dif_pos ex]
  rw [← FlagContact.simplex_vertices ex.choose_spec.1,← FlagContact.simplex_vertices ind]
  exact congrArg (fun s : Set X => s.extremePoints ℝ) ex.choose_spec.2

theorem rim_eval (u : Set X → Bit) {v : Fin 3 → X} (ind : AffineIndependent ℝ v) :
    rim u (Tri v) = u (segment ℝ (v 0) (v 1)) + u (segment ℝ (v 1) (v 2)) +
      u (segment ℝ (v 2) (v 0)) := by
  let w := triFrame (Tri v)
  have ex : ∃ t, AffineIndependent ℝ t ∧ Tri t = Tri v := ⟨v,ind,rfl⟩
  have wi : Function.Injective w := by
    unfold w triFrame
    rw [dif_pos ex]
    exact ex.choose_spec.1.injective
  have use (i) : ∃ a, v a = w i := (triFrame_range ind).subset (mem_range_self i)
  obtain ⟨a,ha⟩ := use 0
  obtain ⟨b,hb⟩ := use 1
  obtain ⟨c,hc⟩ := use 2
  have ab : a ≠ b := fun e => (by decide : (0 : Fin 3) ≠ 1)
    (wi (ha.symm.trans ((congrArg v e).trans hb)))
  have bc : b ≠ c := fun e => (by decide : (1 : Fin 3) ≠ 2)
    (wi (hb.symm.trans ((congrArg v e).trans hc)))
  have ca : c ≠ a := fun e => (by decide : (2 : Fin 3) ≠ 0)
    (wi (hc.symm.trans ((congrArg v e).trans ha)))
  change u (segment ℝ (w 0) (w 1)) + u (segment ℝ (w 1) (w 2)) +
    u (segment ℝ (w 2) (w 0)) = _
  rw [← ha,← hb,← hc]
  have cases3 :
      (a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) ∨
      (a=1 ∧ b=0 ∧ c=2) ∨ (a=0 ∧ b=2 ∧ c=1) ∨ (a=2 ∧ b=1 ∧ c=0) := by omega
  rcases cases3 with h|h|h|h|h|h <;> rw [h.1,h.2.1,h.2.2] <;>
    simp only [segment_symm ℝ (v 1) (v 0),segment_symm ℝ (v 2) (v 1),
      segment_symm ℝ (v 0) (v 2),add_comm,add_left_comm,add_assoc]

theorem rim_tri (u : Set X → Bit) {x y z : X} (ind : AffineIndependent ℝ ![x,y,z]) :
    rim u (convexHull ℝ {x,y,z}) = u (segment ℝ x y) + u (segment ℝ y z) +
      u (segment ℝ z x) := by
  have eq : Tri ![x,y,z] = convexHull ℝ {x,y,z} := by
    simp [Tri,Matrix.range_cons,Matrix.range_cons_empty]
    congr 1
    ext w
    simp only [mem_insert_iff,mem_singleton_iff,or_assoc,or_comm,or_left_comm]
  rw [← eq]
  exact rim_eval u ind

theorem rim_edges (u : Set X → Bit) {S : Set X}
    (tri : ∃ t : Fin 3 → X, AffineIndependent ℝ t ∧ Tri t = S)
    (h : ∀ x ∈ S, ∀ y ∈ S, u (segment ℝ x y) = 0) : rim u S = 0 := by
  obtain ⟨t,ind,rfl⟩ := tri
  have m (i) : t i ∈ Tri t := subset_convexHull ℝ _ (mem_range_self i)
  rw [rim_eval u ind,h _ (m 0) _ (m 1),h _ (m 1) _ (m 2),h _ (m 2) _ (m 0),zero_add,zero_add]

theorem rim_opposite (u : Set X → Bit) {v : Fin 4 → X} (ind : AffineIndependent ℝ v)
    (k : Fin 4) :
    rim u (opposite v k) =
      u (segment ℝ (v (k.succAbove 0)) (v (k.succAbove 1))) +
      u (segment ℝ (v (k.succAbove 1)) (v (k.succAbove 2))) +
      u (segment ℝ (v (k.succAbove 2)) (v (k.succAbove 0))) := by
  have eq : Tri (v ∘ k.succAbove) = opposite v k := by
    rw [Tri,range_comp,Fin.range_succAbove,compl_eq_univ_diff,opposite]
  rw [← eq]
  exact rim_eval u (ind.comp_embedding (⟨k.succAbove,Fin.succAbove_right_injective⟩ :
      Fin 3 ↪ Fin 4))

theorem rim_sum (u : Set X → Bit) {v : Fin 4 → X} (ind : AffineIndependent ℝ v) :
    ∑ j : Fin 4, rim u (opposite v j) = 0 := by
  let e (a b : Fin 4) := u (segment ℝ (v a) (v b))
  have sym (i k) : e i k = e k i := congrArg u (segment_symm ℝ _ _)
  rw [Fin.sum_univ_four]
  simp only [rim_opposite u ind]
  change (e 1 2 + e 2 3 + e 3 1) + (e 0 2 + e 2 3 + e 3 0) +
    (e 0 1 + e 1 3 + e 3 0) + (e 0 1 + e 1 2 + e 2 0) = 0
  rw [sym 3 1,sym 2 0]
  let s := e 1 2 + e 2 3 + e 1 3 + e 0 2 + e 3 0 + e 0 1
  refine Eq.trans ?_ ((by decide : ∀ t : Bit, t + t = 0) s)
  unfold s
  abel

#print axioms rim_eval
#print axioms rim_sum
#print axioms rim_linear
end PolyHex.Topp
