import ForestWalk
import Parity

/-!
# Propagating Boolean phases on a finite routed forest

An edge stores one bit, shared by both darts. A symmetric prescribed
increment is applied at each turn. The lower numbered tip of each
path is assigned phase zero.
-/
namespace PolyHex.Forest.Track
open Parity
local infixl:65 " ⊕₂ " => addBit
variable {D V : Type} [Finite D] (t : Track D V)

open scoped Classical in
private noncomputable def wave [Finite D] (g : D → Bool) (d : D) : Bool :=
  if _h : t.turn (t.rev d) = t.rev d then false
  else wave g (t.turn (t.rev d)) ⊕₂ g (t.rev d)
termination_by t.rank d
decreasing_by exact t.decrease d _h

private theorem wave_step (g : D → Bool) (d : D) (h : t.turn d ≠ d) :
    t.wave g (t.rev d) = t.wave g (t.turn d) ⊕₂ g d := by
  rw [wave,dif_neg (by rw [t.back]; exact h),t.back]

theorem phases (g : D → Bool) (symm : ∀ d, g (t.turn d) = g d) :
    ∃ φ : D → Bool, (∀ d, φ (t.rev d) = φ d) ∧
      (∀ d, t.turn d ≠ d → φ (t.turn d) = φ d ⊕₂ g d) ∧
      (∀ d, t.turn d = d → φ d = false ∨ φ (t.finish d) = false) := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin D
  let go := fun d => e (t.finish d) < e (t.finish (t.rev d))
  have reverse (d) : go (t.rev d) ↔ ¬ go d := by
    unfold go
    rw [t.back,not_lt]
    exact ⟨le_of_lt,fun h => lt_of_le_of_ne h (e.injective.ne (t.opposite d).symm)⟩
  have other (d) (h : t.turn d ≠ d) : go (t.turn d) ↔ ¬ go d := by
    have ne : t.turn (t.turn d) ≠ t.turn d := fun eq => h (t.paired.injective eq)
    rw [← reverse d]
    unfold go
    rw [t.back,t.along_turn (t.turn d) ne,t.paired,t.along_turn d h]
  let φ := fun d => if go d then t.wave g d else t.wave g (t.rev d)
  have zero (d) (h : t.turn d = d) (no : ¬ go d) : φ d = false := by
    unfold φ
    rw [if_neg no,wave,dif_pos (by rw [t.back]; exact h)]
  refine ⟨φ,?_,?_,?_⟩
  · intro d
    unfold φ
    by_cases hd : go d
    · rw [if_pos hd,if_neg (fun h => (reverse d).mp h hd),t.back d]
    · rw [if_neg hd,if_pos ((reverse d).mpr hd)]
  · intro d h
    unfold φ
    by_cases hd : go d
    · have ne : t.turn (t.turn d) ≠ t.turn d := fun eq => h (t.paired.injective eq)
      rw [if_pos hd,if_neg (fun u => (other d h).mp u hd),t.wave_step g _ ne,t.paired,symm]
    · rw [if_neg hd,if_pos ((other d h).mpr hd),t.wave_step g _ h]
      exact (by decide : ∀ a b : Bool, a = (a ⊕₂ b) ⊕₂ b) _ _
  · intro d h
    by_cases hd : go d
    · right
      apply zero _ (t.tip d)
      unfold go at hd ⊢
      rw [t.return_tip d h,t.stop (t.rev (t.finish d)) (by rw [t.back,t.tip]),t.back]
      rw [t.stop (t.rev d) (by rw [t.back,h]),t.back] at hd
      exact not_lt.mpr hd.le
    · exact Or.inl (zero d h hd)

#print axioms phases
end PolyHex.Forest.Track
