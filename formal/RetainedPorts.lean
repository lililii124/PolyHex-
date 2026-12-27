import AttachedTree

/-!
# Distinct facets and even degrees

Each outgoing incidence at a tetrahedron has a geometric slot, indexed
by the omitted vertex. Distinct neighbors use distinct slots. At degree
four every slot occurs, so every child of the center split has an exit.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained
variable (R : p.Retained s)

noncomputable section

def slot (i : p.Leftover) (j : R.Next (.inr i)) : Fin 4 :=
  Classical.choose (((tet_facet_iff (r.independent i.val) _).mp (R.facet j.property)).exists)

theorem slot_eq (i : p.Leftover) (j : R.Next (.inr i)) :
    opposite (r.vertices i.val) (R.slot i j) = p.chunk i ∩ p.region j.val :=
  Classical.choose_spec (((tet_facet_iff (r.independent i.val) _).mp (R.facet j.property)).exists)

theorem slot_injective (i : p.Leftover) : Function.Injective (R.slot i) := by
  intro a b eq
  let w := r.vertices i.val
  let k := R.slot i a
  let u : Fin 3 → X := w ∘ k.succAbove
  have ind : AffineIndependent ℝ u :=
    (r.independent i.val).comp_embedding
      (⟨k.succAbove,Fin.succAbove_right_injective⟩ : Fin 3 ↪ Fin 4)
  have e : Tri u = opposite w k := by
    rw [Tri,show u = w ∘ k.succAbove from rfl,range_comp,Fin.range_succAbove,
      compl_eq_univ_diff,opposite]
  have ea := e.trans (R.slot_eq i a)
  have eb := e.trans ((congrArg (opposite w) eq).trans (R.slot_eq i b))
  exact Subtype.ext (p.triangle_neighbor_unique ind (.inr i) a.val b.val
    (ea.subset.trans inter_subset_left) (ea.subset.trans inter_subset_right)
    (eb.subset.trans inter_subset_right) (R.ne a.property) (R.ne b.property))

theorem degrees (i : p.Leftover) :
    Nat.card (R.Next (.inr i)) = 0 ∨ Nat.card (R.Next (.inr i)) = 2 ∨
    Nat.card (R.Next (.inr i)) = 4 := by
  have h := Nat.card_le_card_of_injective _ (R.slot_injective i)
  rw [Nat.card_eq_fintype_card (α := Fin 4),Fintype.card_fin] at h
  have := R.degree_even i
  omega

def split (i : p.Leftover) : Prop := Nat.card (R.Next (.inr i)) = 4

theorem all_slots {i : p.Leftover} (h : R.split i) :
    Function.Bijective (R.slot i) := by
  apply (Nat.bijective_iff_injective_and_card _).mpr
  rw [Nat.card_eq_fintype_card (α := Fin 4),Fintype.card_fin]
  exact ⟨R.slot_injective i,h⟩

theorem two {i : p.Leftover} (h : ¬ R.split i) (a : R.Next (.inr i)) :
    Nat.card (R.Next (.inr i)) = 2 := by
  have pos : 0 < Nat.card (R.Next (.inr i)) := Nat.card_pos_iff.mpr ⟨⟨a⟩,inferInstance⟩
  exact ((R.degrees i).resolve_left pos.ne').resolve_right h

private theorem match_on {A : Type} {n : ℕ} (e : A ≃ Fin n) (m : Fin n → Fin n)
    (h : ∀ a, m (m a) = a ∧ m a ≠ a) :
    ∃ f : A → A, Function.Involutive f ∧ ∀ a, f a ≠ a := by
  refine ⟨fun a => e.symm (m (e a)),fun a => ?_,fun a => ?_⟩
  · simp only [e.apply_symm_apply,(h _).1,e.symm_apply_apply]
  · intro eq
    apply (h (e a)).2
    exact (e.apply_symm_apply _).symm.trans (congrArg e eq)

theorem matching (i : p.Leftover) :
    ∃ f : R.Next (.inr i) → R.Next (.inr i), Function.Involutive f ∧ ∀ a, f a ≠ a := by
  rcases R.degrees i with e|e|e
  · exact match_on (Finite.equivFinOfCardEq e) id (by decide)
  · exact match_on (Finite.equivFinOfCardEq e) (fun a => a+1) (by decide)
  · exact match_on (Finite.equivFinOfCardEq e) (fun a => a+2) (by decide)

def mate (i : p.Leftover) := Classical.choose (R.matching i)

theorem mate_mate (i : p.Leftover) (a : R.Next (.inr i)) :
    R.mate i (R.mate i a) = a := (Classical.choose_spec (R.matching i)).1 a

theorem mate_ne (i : p.Leftover) (a : R.Next (.inr i)) :
    R.mate i a ≠ a := (Classical.choose_spec (R.matching i)).2 a

theorem two_exhaust {i : p.Leftover} (h : ¬ R.split i) (a b : R.Next (.inr i)) :
    b = a ∨ b = R.mate i a := by
  let e := Finite.equivFinOfCardEq (R.two h a)
  have ne : e (R.mate i a) ≠ e a := fun eq => R.mate_ne i a (e.injective eq)
  exact ((by decide : ∀ i j k : Fin 2, j ≠ i → k = i ∨ k = j)
    (e a) (e (R.mate i a)) (e b) ne).imp (fun eq => e.injective eq) (fun eq => e.injective eq)

#print axioms slot_eq
#print axioms slot_injective
#print axioms degrees
#print axioms all_slots
#print axioms two
#print axioms matching
#print axioms mate_mate
#print axioms mate_ne
#print axioms two_exhaust

end
end Retained
end PolyHex.Prescribed.Peaks
