import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Function.Iterate

/-!
# Following matched edges of a finite forest

Darts point outward from their source. Reversal crosses an edge, and
a turn at a vertex pairs two outgoing darts. A fixed turn is a tip.
Heights need only increase strictly on edges pointing away from a root.
Each vertex has at most one edge towards a smaller height.
-/

namespace PolyHex.Forest

structure Track (D : Type) (V : Type) where
  src : D → V
  rev : D → D
  turn : D → D
  back : Function.Involutive rev
  paired : Function.Involutive turn
  same : ∀ d, src (turn d) = src d
  unique : ∀ d e, src d = src e → src (rev d) = src (rev e) → d = e
  height : V → ℕ
  step : ∀ d, height (src d) ≠ height (src (rev d))
  lower : ∀ d e, src d = src e → height (src (rev d)) < height (src d) →
    height (src (rev e)) < height (src e) → d = e

namespace Track
variable {D V : Type} (t : Track D V)

def forward (d : D) : D := t.turn (t.rev d)

theorem forward_injective : Function.Injective t.forward :=
  t.paired.injective.comp t.back.injective

theorem reflect (d : D) : t.forward (t.rev (t.forward d)) = t.rev d := by
  rw [forward, t.back, forward, t.paired]

theorem rev_ne (d : D) : t.rev d ≠ d := by
  intro eq
  exact t.step d (by rw [eq])

/-- Once the walk goes up in height it cannot descend again. -/
theorem increasing (d : D) (h : t.turn (t.rev d) ≠ t.rev d)
    (up : t.height (t.src d) < t.height (t.src (t.rev d))) :
    t.height (t.src (t.forward d)) < t.height (t.src (t.rev (t.forward d))) := by
  apply lt_of_le_of_ne _ (t.step _)
  by_contra! bad
  apply h
  exact t.lower (t.forward d) (t.rev d) (t.same _) bad (by rw [t.back]; exact up)

/-- The path cannot reach its own reversal. Removing the first and last
    steps from such a path would give a shorter counterexample. -/
theorem no_reversal (d : D) (n : ℕ)
    (legal : ∀ k < n, t.forward (t.forward^[k] d) ≠ t.rev (t.forward^[k] d)) :
    t.forward^[n] d ≠ t.rev d := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    match n with
    | 0 => exact (t.rev_ne d).symm
    | 1 => exact legal 0 (by decide)
    | m+2 =>
      intro eq
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply'] at eq
      refine ih m (by omega) (t.forward d) ?_ (t.forward_injective (eq.trans (t.reflect d).symm))
      intro k hk
      have hk' := legal (k+1) (by omega)
      rwa [Function.iterate_succ_apply] at hk'

noncomputable section
section
variable [Finite D]

def ceiling : ℕ := by
  letI := Fintype.ofFinite D
  exact Finset.univ.sup (fun d => t.height (t.src d))

theorem le_ceiling (d : D) : t.height (t.src d) ≤ t.ceiling := by
  letI := Fintype.ofFinite D
  exact Finset.le_sup (f:=fun d => t.height (t.src d)) (Finset.mem_univ d)

/-- Descending darts are ranked above ascending darts. Within either
    class the rank drops by strict monotonicity of the height. -/
def rank (d : D) : ℕ :=
  if t.height (t.src d) < t.height (t.src (t.rev d))
  then t.ceiling - t.height (t.src d)
  else t.ceiling + 1 + t.height (t.src d)

theorem decrease (d : D) (h : t.turn (t.rev d) ≠ t.rev d) :
    t.rank (t.turn (t.rev d)) < t.rank d := by
  change t.rank (t.forward d) < t.rank d
  have src : t.src (t.forward d) = t.src (t.rev d) := t.same _
  have bound := t.le_ceiling (t.rev d)
  by_cases up : t.height (t.src d) < t.height (t.src (t.rev d))
  · rw [rank,rank,if_pos (t.increasing d h up),if_pos up,src]
    omega
  · have different := t.step d
    rw [rank,rank,if_neg up,src]
    split <;> omega

theorem walk_induction (P : D → Prop)
    (stop : ∀ d, t.turn (t.rev d) = t.rev d → P d)
    (next : ∀ d, t.turn (t.rev d) ≠ t.rev d → P (t.turn (t.rev d)) → P d)
    (d : D) : P d := by
  generalize eq : t.rank d = n
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases h : t.turn (t.rev d) = t.rev d
    · exact stop d h
    · exact next d h (ih _ ((t.decrease d h).trans_eq eq) _ rfl)

end

open scoped Classical in
def finish [Finite D] (d : D) : D :=
  if _h : t.turn (t.rev d) = t.rev d then t.rev d else finish (t.turn (t.rev d))
termination_by t.rank d
decreasing_by exact t.decrease d _h

variable [Finite D]

theorem stop (d : D) (h : t.turn (t.rev d) = t.rev d) : t.finish d = t.rev d := by
  rw [finish,dif_pos h]

theorem next (d : D) (h : t.turn (t.rev d) ≠ t.rev d) :
    t.finish d = t.finish (t.turn (t.rev d)) := by
  rw [finish,dif_neg h]

theorem tip (d : D) : t.turn (t.finish d) = t.finish d := by
  refine t.walk_induction (fun e => t.turn (t.finish e) = t.finish e) ?_ ?_ d
  · intro e h
    rw [t.stop e h,h]
  · intro e h ih
    rw [t.next e h]
    exact ih

end

def Legal (d : D) (n : ℕ) : Prop :=
  ∀ k < n, t.forward (t.forward^[k] d) ≠ t.rev (t.forward^[k] d)

theorem append {d e : D} {m n : ℕ} (a : t.Legal d m) (join : t.forward^[m] d = e)
    (b : t.Legal e n) : t.Legal d (m+n) := by
  intro k hk
  rcases lt_or_ge k m with lt|ge
  · exact a k lt
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le ge
    rw [add_comm m j,Function.iterate_add_apply,join]
    exact b j (by omega)

/-- An ascent at the first edge forces strict ascent to the end.
    Conversely, descent at the last edge forces strict descent from
    the start. The two statements also track the direction of the
    edge at the other end. -/
theorem slopes (d : D) (n : ℕ) (legal : t.Legal d n) :
    (t.height (t.src d) < t.height (t.src (t.rev d)) →
      t.height (t.src d) < t.height (t.src (t.rev (t.forward^[n] d))) ∧
      t.height (t.src (t.forward^[n] d)) < t.height (t.src (t.rev (t.forward^[n] d)))) ∧
    (t.height (t.src (t.rev (t.forward^[n] d))) < t.height (t.src (t.forward^[n] d)) →
      t.height (t.src (t.rev (t.forward^[n] d))) < t.height (t.src d)) := by
  induction n with
  | zero => exact ⟨fun h => ⟨h,h⟩,fun h => h⟩
  | succ n ih =>
    have prev := ih (fun k hk => legal k (Nat.lt_succ_of_lt hk))
    let e := t.forward^[n] d
    have src : t.src (t.forward e) = t.src (t.rev e) := t.same _
    have dir := t.increasing e (legal n (Nat.lt_succ_self n))
    rw [Function.iterate_succ_apply']
    constructor
    · intro up
      obtain ⟨less,rise⟩ := prev.1 up
      exact ⟨less.trans (src ▸ dir rise : t.height (t.src (t.rev e)) <
        t.height (t.src (t.rev (t.forward e)))),dir rise⟩
    · intro down
      have falling : t.height (t.src (t.rev e)) < t.height (t.src e) := by
        rcases lt_or_gt_of_ne (t.step e) with h|h
        · exact (lt_asymm (dir h) down).elim
        · exact h
      exact down.trans (src.symm ▸ prev.2 falling :
        t.height (t.src (t.forward e)) < t.height (t.src d))

/-- A nonempty legal walk cannot end at its starting vertex. -/
theorem no_loop (d : D) (n : ℕ) (legal : t.Legal d n) :
    t.src d ≠ t.src (t.rev (t.forward^[n] d)) := by
  intro eq
  have slope := t.slopes d n legal
  have start : t.height (t.src (t.rev d)) < t.height (t.src d) := by
    rcases lt_or_gt_of_ne (t.step d) with h|h
    · exact (((slope.1 h).1).ne (congrArg t.height eq)).elim
    · exact h
  have last : t.height (t.src (t.forward^[n] d)) <
      t.height (t.src (t.rev (t.forward^[n] d))) := by
    rcases lt_or_gt_of_ne (t.step (t.forward^[n] d)) with h|h
    · exact h
    · exact ((slope.2 h).ne (congrArg t.height eq.symm)).elim
  have same := t.lower d (t.rev (t.forward^[n] d)) eq start (by rw [t.back]; exact last)
  exact t.no_reversal d n legal ((congrArg t.rev same).trans (t.back _)).symm

theorem simple (d : D) (n : ℕ) (legal : t.Legal d n) (i j : ℕ)
    (lt : i ≤ j) (le : j ≤ n) :
    t.src (t.forward^[i] d) ≠ t.src (t.rev (t.forward^[j] d)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le lt
  rw [add_comm i k,Function.iterate_add_apply]
  apply t.no_loop
  intro m hm
  rw [← Function.iterate_add_apply]
  exact legal _ (by omega)

variable [Finite D]

/-- From the initial dart to the last dart just before the terminal tip. -/
theorem route (d : D) :
    ∃ n, t.Legal d n ∧ t.forward^[n] d = t.rev (t.finish d) := by
  refine t.walk_induction
    (fun e => ∃ n, t.Legal e n ∧ t.forward^[n] e = t.rev (t.finish e)) ?_ ?_ d
  · intro e h
    exact ⟨0,fun k hk => (Nat.not_lt_zero k hk).elim,by rw [t.stop e h,t.back]; rfl⟩
  · intro e h ih
    obtain ⟨n,allowed,endpt⟩ := ih
    have first : t.Legal e 1 := by
      intro k hk
      rw [show k = 0 by omega]
      exact h
    refine ⟨1+n,t.append first (e:=t.forward e) rfl allowed,?_⟩
    rw [t.next e h,add_comm,Function.iterate_succ_apply]
    exact endpt

theorem no_return (d : D) : t.finish d ≠ d := by
  obtain ⟨n,allowed,endpt⟩ := t.route d
  exact fun h => t.no_reversal d n allowed (endpt.trans (congrArg t.rev h))

omit [Finite D] in
theorem reverse_step (d : D) (h : t.turn (t.rev d) ≠ t.rev d) :
    t.turn (t.rev (t.rev (t.forward d))) ≠ t.rev (t.rev (t.forward d)) := by
  rw [t.back,forward,t.paired]
  exact h.symm

theorem reverse_route (d : D) :
    ∃ n, t.Legal (t.finish d) n ∧ t.forward^[n] (t.finish d) = t.rev d := by
  refine t.walk_induction
    (fun e => ∃ n, t.Legal (t.finish e) n ∧ t.forward^[n] (t.finish e) = t.rev e) ?_ ?_ d
  · intro e h
    exact ⟨0,fun k hk => (Nat.not_lt_zero k hk).elim,t.stop e h⟩
  · intro e h ih
    rw [t.next e h]
    obtain ⟨n,allowed,endpt⟩ := ih
    have last : t.Legal (t.rev (t.forward e)) 1 := by
      intro k hk
      rw [show k = 0 by omega]
      exact t.reverse_step e h
    refine ⟨n+1,t.append allowed endpt last,?_⟩
    rw [Function.iterate_succ_apply',endpt]
    exact t.reflect e

theorem mate (d : D) : t.finish (t.finish d) = t.finish (t.rev d) := by
  refine t.walk_induction (fun e => t.finish (t.finish e) = t.finish (t.rev e)) ?_ ?_ d
  · intro e h
    rw [t.stop e h]
  · intro e h ih
    rw [t.next e h,ih]
    have eq := t.next _ (t.reverse_step e h)
    rw [t.back,forward,t.paired] at eq
    exact eq

theorem opposite (d : D) : t.finish d ≠ t.finish (t.rev d) :=
  fun eq => t.no_return (t.finish d) ((t.mate d).trans eq.symm)

theorem return_tip (d : D) (h : t.turn d = d) : t.finish (t.finish d) = d := by
  rw [t.mate,t.stop (t.rev d) (by rw [t.back,h]),t.back]

theorem along_turn (d : D) (h : t.turn d ≠ d) : t.finish (t.rev d) = t.finish (t.turn d) := by
  rw [t.next (t.rev d) (by rw [t.back]; exact h),t.back]

theorem distinct (d : D) (h : t.turn d ≠ d) : t.finish d ≠ t.finish (t.turn d) := by
  rw [← t.along_turn d h]
  exact t.opposite d

/-- Each dart appears in a legal tip-to-tip route, oriented from the
    terminal tip of the reverse dart towards its own terminal tip. -/
theorem through (d : D) :
    ∃ m n, t.Legal (t.finish (t.rev d)) (m+n) ∧
      t.forward^[m] (t.finish (t.rev d)) = d ∧
      t.forward^[m+n] (t.finish (t.rev d)) = t.rev (t.finish d) := by
  obtain ⟨m,left,start⟩ := t.reverse_route (t.rev d)
  rw [t.back] at start
  obtain ⟨n,right,stop⟩ := t.route d
  refine ⟨m,n,t.append left start right,start,?_⟩
  rw [add_comm,Function.iterate_add_apply,start]
  exact stop

#print axioms forward_injective
#print axioms reflect
#print axioms increasing
#print axioms no_reversal
#print axioms le_ceiling
#print axioms decrease
#print axioms walk_induction
#print axioms finish
#print axioms stop
#print axioms next
#print axioms tip
#print axioms append
#print axioms slopes
#print axioms no_loop
#print axioms simple
#print axioms route
#print axioms no_return
#print axioms reverse_step
#print axioms reverse_route
#print axioms mate
#print axioms opposite
#print axioms return_tip
#print axioms along_turn
#print axioms distinct
#print axioms through

end Track
end PolyHex.Forest
