import ForestWalk
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Unoriented paths in a matched forest

Choose a numbering of the darts and name a route by the earlier of
its two tips. The resulting equality test on paths is independent
of that numbering. Each path has two distinct tips.
-/
namespace PolyHex.Forest.Track
open scoped Classical
noncomputable section

variable {D V : Type} (t : Track D V)

abbrev Tips := {d : D // t.turn d = d}

private def code (D : Type) [Finite D] : D ↪ ℕ :=
  Classical.choice (by
    obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin D
    exact ⟨⟨fun d => (e d).val,fun _ _ h => e.injective (Fin.ext h)⟩⟩)

variable [Finite D]

abbrev Paths := {d : D // t.turn d = d ∧ code D d < code D (t.finish d)}

def first (p : t.Paths) : D := p.val
def last (p : t.Paths) : D := t.finish p.val

theorem first_tip (p : t.Paths) : t.turn (t.first p) = t.first p := p.property.1
theorem last_tip (p : t.Paths) : t.turn (t.last p) = t.last p := t.tip _
theorem ends_distinct (p : t.Paths) : t.first p ≠ t.last p := (t.no_return _).symm
theorem finish_first (p : t.Paths) : t.finish (t.first p) = t.last p := rfl
theorem finish_last (p : t.Paths) : t.finish (t.last p) = t.first p :=
  t.return_tip _ p.property.1

private def representative (d : D) (tip : t.turn d = d) : t.Paths :=
  if h : code D d < code D (t.finish d) then ⟨d,tip,h⟩
  else ⟨t.finish d,t.tip d,by
    rw [t.return_tip d tip]
    exact lt_of_le_of_ne (le_of_not_gt h) ((code D).injective.ne (t.no_return d))⟩

private theorem rep_finish (d : D) (hd : t.turn d = d) :
    t.representative (t.finish d) (t.tip d) = t.representative d hd := by
  apply Subtype.ext
  have ne := (code D).injective.ne (t.no_return d)
  have eq := t.return_tip d hd
  have eqcode := congrArg (code D) eq
  unfold representative
  split <;> split
  · omega
  · rfl
  · exact eq
  · omega

def path (d : D) : t.Paths := t.representative (t.finish d) (t.tip d)

theorem path_rev (d : D) : t.path (t.rev d) = t.path d := by
  have eq := t.rep_finish (t.finish d) (t.tip d)
  simp only [t.mate] at eq
  exact eq

theorem path_finish (d : D) : t.path (t.finish d) = t.path d :=
  t.rep_finish _ (t.tip d)

theorem path_first (p : t.Paths) : t.path (t.first p) = p := by
  unfold path
  have h : code D (t.first p) < code D (t.finish (t.first p)) := p.property.2
  rw [t.rep_finish _ (t.first_tip p), representative, dif_pos h]
  rfl

theorem path_last (p : t.Paths) : t.path (t.last p) = p :=
  (t.path_finish (t.first p)).trans (t.path_first p)

theorem path_ends (d : D) :
    (t.first (t.path d) = t.finish d ∧ t.last (t.path d) = t.finish (t.rev d)) ∨
    (t.first (t.path d) = t.finish (t.rev d) ∧ t.last (t.path d) = t.finish d) := by
  unfold path representative
  split
  · exact Or.inl ⟨rfl,t.mate d⟩
  · exact Or.inr ⟨t.mate d,t.return_tip _ (t.tip d)⟩

theorem path_eq (d e : D) : t.path d = t.path e ↔
    t.finish d = t.finish e ∨ t.finish d = t.finish (t.rev e) := by
  constructor
  · intro eq
    have h := t.path_ends d
    rw [eq] at h
    rcases h with ⟨a,_⟩ | ⟨_,a⟩ <;>
      rcases t.path_ends e with ⟨b,c⟩|⟨b,c⟩
    · exact Or.inl (a.symm.trans b)
    · exact Or.inr (a.symm.trans b)
    · exact Or.inr (a.symm.trans c)
    · exact Or.inl (a.symm.trans c)
  · rintro (h|h)
    · rw [← t.path_finish d,h,t.path_finish]
    · rw [← t.path_finish d,h,t.path_finish,t.path_rev]

theorem path_turn (d : D) : t.path (t.turn d) = t.path d := by
  by_cases h : t.turn d = d
  · rw [h]
  exact (t.path_eq _ _).mpr (Or.inr (t.along_turn d h).symm)

/-- The two choices of endpoint enumerate all fixed darts exactly once. -/
def tipsEquiv : Bool × t.Paths ≃ t.Tips where
  toFun x := if x.1 then ⟨t.last x.2,t.last_tip _⟩ else ⟨t.first x.2,t.first_tip _⟩
  invFun y := (decide (y.val = t.last (t.path y.val)),t.path y.val)
  left_inv := by
    rintro ⟨b,p⟩
    cases b <;> simp [t.path_first,t.path_last,t.ends_distinct]
  right_inv := by
    rintro ⟨d,hd⟩
    apply Subtype.ext
    have rev : t.finish (t.rev d) = d := (t.mate d).symm.trans (t.return_tip d hd)
    rcases t.path_ends d with ⟨_,h⟩|⟨h,_⟩
    · simp [h,rev]
    · have a := h.trans rev
      have b : d ≠ t.last (t.path d) := fun e => t.ends_distinct _ (a.trans e)
      simp [b,a]

theorem paths_count : 2 * Nat.card t.Paths = Nat.card t.Tips := by
  have eq := Nat.card_congr t.tipsEquiv
  rwa [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at eq

#print axioms first_tip
#print axioms last_tip
#print axioms ends_distinct
#print axioms finish_first
#print axioms finish_last
#print axioms path_rev
#print axioms path_finish
#print axioms path_first
#print axioms path_last
#print axioms path_ends
#print axioms path_eq
#print axioms path_turn
#print axioms tipsEquiv
#print axioms paths_count

end
end PolyHex.Forest.Track
