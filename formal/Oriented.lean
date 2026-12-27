import SingularData
import Mathlib.Tactic.Linarith

/-!
# Directed and reversal-invariant singular boundary tests over the two-element field

Directed edges are compared as functions on the closed unit interval.
The standard singular boundary uses AB, BC and AC. Converting an undirected
chain uses a fixed representative for each unoriented path and a finite
chain of degenerate simplices chosen independently of all evaluations.
-/

namespace PolyHex.Singular
open PolyHex.Parity
noncomputable section
local infixl:65 " ⊕₂ " => addBit

variable {K : Set X} {q : ℕ}

structure DirectedTest (w : Path → Bool) : Prop where
  congr : ∀ {a b : Path}, Set.EqOn a b (Set.Icc 0 1) → w a = w b

def directedRim (w : Path → Bool) (s : Simplex K) :=
  (w (side s.map A B) ⊕₂ w (side s.map B C)) ⊕₂ w (side s.map A C)

def DirectedBounds (K : Set X) (edges : Fin q → X × X) (v : Fin q → Bool) : Prop :=
  ∃ chain : List (Simplex K), ∀ w : Path → Bool, DirectedTest w →
    total chain (directedRim w) = dot v (fun j => w (line (edges j).1 (edges j).2))

private theorem append_eval {α : Type} (xs ys : List α) (f : α → Bool) :
    total (xs ++ ys) f = total xs f ⊕₂ total ys f := by
  have assoc : ∀ a b c : Bool, a ⊕₂ (b ⊕₂ c) = (a ⊕₂ b) ⊕₂ c := by decide
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, total, ih, total, assoc]

theorem directedRim_eq_rim {w : Path → Bool} (test : Test w) (s : Simplex K) :
    directedRim w s = rim w s := by
  unfold directedRim rim
  rw [← rev_side s.map A C, test.reverse]

theorem DirectedBounds.forget {edges : Fin q → X × X} {v : Fin q → Bool}
    (h : DirectedBounds K edges v) : Bounds K edges v := by
  obtain ⟨chain, valid⟩ := h
  refine ⟨chain, fun w test => ?_⟩
  rw [← funext (directedRim_eq_rim (K := K) test)]
  exact valid w ⟨test.congr⟩

/- Representatives of unoriented paths, respecting restriction to [0,1]. -/

private abbrev unit := Set.Icc (0 : ℝ) 1

private theorem rev_congr_on {a b : Path} (eq : Set.EqOn a b unit) :
    Set.EqOn (rev a) (rev b) unit := by
  intro t ht
  apply eq
  constructor <;> linarith only [ht.1, ht.2]

private theorem rev_twice (a : Path) : rev (rev a) = a := by
  funext t
  simp only [rev, sub_sub_cancel]

def EquivalentPath (a b : Path) : Prop := Set.EqOn a b unit ∨ Set.EqOn (rev a) b unit

def pathSetoid : Setoid Path where
  r := EquivalentPath
  iseqv := by
    constructor
    · exact fun _ => Or.inl (fun _ _ => rfl)
    · intro a b h
      rcases h with direct | backward
      · exact Or.inl direct.symm
      · have e := rev_congr_on backward.symm
        rw [rev_twice] at e
        exact Or.inr e
    · intro a b c ab bc
      rcases ab with ab | ab <;> rcases bc with bc | bc
      · exact Or.inl (ab.trans bc)
      · exact Or.inr ((rev_congr_on ab).trans bc)
      · exact Or.inr (ab.trans bc)
      · have e := rev_congr_on ab
        rw [rev_twice] at e
        exact Or.inl (e.trans bc)

def representative (p : Path) : Path := (Quotient.mk pathSetoid p).out

theorem represents (p : Path) : EquivalentPath p (representative p) :=
  Quotient.exact (Quotient.out_eq (Quotient.mk pathSetoid p)).symm

theorem representative_eq {p q : Path} (h : EquivalentPath p q) :
    representative p = representative q :=
  congrArg Quotient.out (Quotient.sound (s := pathSetoid) h)

theorem representative_test (w : Path → Bool) : Test (fun p => w (representative p)) where
  congr := fun h => congrArg w (representative_eq (Or.inl h))
  reverse := fun p => congrArg w (representative_eq (p := p) (q := rev p)
    (Or.inr (fun _ _ => rfl))).symm

/- Continuity and range certificates for paths that actually occur. -/

structure InPath (K : Set X) where
  curve : Path
  cont : ContinuousOn curve (Set.Icc 0 1)
  into : Set.MapsTo curve (Set.Icc 0 1) K

private theorem line_continuous (x y : X) : Continuous (line x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

private theorem line_in_delta {x y : X} (hx : x ∈ Δ) (hy : y ∈ Δ) :
    Set.MapsTo (line x y) unit Δ := by
  intro t ht
  constructor
  · intro i
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i))
      (mul_nonneg ht.1 (hy.1 i))
  · simp only [line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      _ = (1-t) * (x 0 + x 1 + x 2) + t * (y 0 + y 1 + y 2) := by ring
      _ = 1 := by rw [hx.2, hy.2]; ring

private theorem vertexA : A ∈ Δ := by
  constructor
  · intro i
    fin_cases i <;> simp [A]
  · simp [A]

private theorem vertexB : B ∈ Δ := by
  constructor
  · intro i
    fin_cases i <;> simp [B]
  · simp [B]

private theorem vertexC : C ∈ Δ := by
  constructor
  · intro i
    fin_cases i <;> simp [C]
  · simp [C]

def onSide (s : Simplex K) {a b : X} (ha : a ∈ Δ) (hb : b ∈ Δ) : InPath K :=
  ⟨side s.map a b, s.cont.comp (line_continuous a b).continuousOn (line_in_delta ha hb),
   s.into.comp (line_in_delta ha hb)⟩

private theorem second_in_unit : Set.MapsTo (fun x : X => x 1) Δ unit := by
  intro p hp
  exact ⟨hp.1 1, by linarith only [hp.1 0, hp.1 2, hp.2]⟩

def folded (p : InPath K) : Simplex K :=
  ⟨fun x => p.curve (x 1), p.cont.comp (continuous_apply (1 : Fin 3)).continuousOn second_in_unit,
   p.into.comp second_in_unit⟩

def constantZero (p : InPath K) : Simplex K :=
  ⟨fun _ => p.curve 0, continuousOn_const, fun _ _ => p.into (Set.left_mem_Icc.mpr zero_le_one)⟩

def reversalPair (p : InPath K) : List (Simplex K) := [folded p, constantZero p]

/-- The sides of the fold are the path, its reverse and the constant at its
    initial point. The constant simplex removes exactly the constant side. -/
theorem reversalPair_eval (p : InPath K) (w : Path → Bool) :
    total (reversalPair p) (directedRim w) = w p.curve ⊕₂ w (rev p.curve) := by
  have ab : side (folded p).map A B = p.curve := by
    funext t
    change p.curve ((1 - t) * 0 + t * 1) = p.curve t
    rw [mul_zero, zero_add, mul_one]
  have bc : side (folded p).map B C = rev p.curve := by
    funext t
    change p.curve ((1 - t) * 1 + t * 0) = p.curve (1-t)
    rw [mul_zero, add_zero, mul_one]
  have ac : side (folded p).map A C = fun _ => p.curve 0 := by
    funext t
    change p.curve ((1 - t) * 0 + t * 0) = p.curve 0
    rw [mul_zero, mul_zero, add_zero]
  have bit : ∀ x y z : Bool,
      ((x ⊕₂ y) ⊕₂ z) ⊕₂ (((z ⊕₂ z) ⊕₂ z) ⊕₂ false) = x ⊕₂ y := by decide
  unfold reversalPair
  rw [total, total]
  unfold directedRim
  rw [ab, bc, ac]
  exact bit _ _ _

def correction (p : InPath K) : List (Simplex K) := by
  classical
  exact if Set.EqOn p.curve (representative p.curve) unit then [] else reversalPair p

theorem correction_eval (p : InPath K) {w : Path → Bool} (test : DirectedTest w) :
    total (correction p) (directedRim w) = w p.curve ⊕₂ w (representative p.curve) := by
  classical
  unfold correction
  split
  next same =>
    rw [total, test.congr same]
    exact (by decide : ∀ b : Bool, false = b ⊕₂ b) _
  next different =>
    have h := (represents p.curve).resolve_left different
    rw [reversalPair_eval, test.congr h]

/- Correct the three directed sides, then the selected original edges. -/

def orientOne (s : Simplex K) : List (Simplex K) :=
  s :: (correction (onSide s vertexA vertexB) ++
    (correction (onSide s vertexB vertexC) ++ correction (onSide s vertexA vertexC)))

theorem orientOne_eval (s : Simplex K) {w : Path → Bool} (test : DirectedTest w) :
    total (orientOne s) (directedRim w) = rim (fun p => w (representative p)) s := by
  have bit : ∀ a b c x y z : Bool,
      ((a ⊕₂ b) ⊕₂ c) ⊕₂ ((a ⊕₂ x) ⊕₂ ((b ⊕₂ y) ⊕₂ (c ⊕₂ z))) = (x ⊕₂ y) ⊕₂ z := by
    decide
  rw [← directedRim_eq_rim (representative_test w) s]
  unfold orientOne
  rw [total, append_eval, append_eval, correction_eval _ test, correction_eval _ test,
      correction_eval _ test]
  exact bit _ _ _ _ _ _

def orientChain (chain : List (Simplex K)) := chain.flatMap orientOne

theorem orientChain_eval (chain : List (Simplex K)) {w : Path → Bool} (test : DirectedTest w) :
    total (orientChain chain) (directedRim w) =
      total chain (rim (fun p => w (representative p))) := by
  unfold orientChain
  induction chain with
  | nil => rfl
  | cons s chain ih =>
    rw [List.flatMap_cons, append_eval, orientOne_eval s test, ih, total]

private def initial (n : ℕ) : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩

def orientEdges : {n : ℕ} → (Fin n → InPath K) → (Fin n → Bool) → List (Simplex K)
  | 0, _, _ => []
  | n+1, P, v =>
    (if v (initial n) then correction (P (initial n)) else []) ++
    orientEdges (fun j : Fin n => P j.succ) (fun j => v j.succ)

theorem orientEdges_eval (P : Fin q → InPath K) (v : Fin q → Bool)
    {w : Path → Bool} (test : DirectedTest w) :
    total (orientEdges P v) (directedRim w) =
      dot v (fun j => w (P j).curve) ⊕₂ dot v (fun j => w (representative (P j).curve)) := by
  have evalIf (b : Bool) (p : InPath K) :
      total (if b then correction p else []) (directedRim w) =
        (b && w p.curve) ⊕₂ (b && w (representative p.curve)) := by
    cases b
    · rfl
    · exact correction_eval p test
  have shuffle : ∀ a b c d : Bool, (a ⊕₂ b) ⊕₂ (c ⊕₂ d) = (a ⊕₂ c) ⊕₂ (b ⊕₂ d) := by
    decide
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [orientEdges, append_eval, evalIf, ih _ _]
    exact shuffle _ _ _ _

/-- Reversal adds no mod-two boundary classes when the given edges lie in K.
    The entire corrected chain is chosen before quantifying over directed tests. -/
theorem directed_iff_bounds (K : Set X) (edges : Fin q → X × X) (v : Fin q → Bool)
    (segments : ∀ j, Set.MapsTo (line (edges j).1 (edges j).2) (Set.Icc 0 1) K) :
    DirectedBounds K edges v ↔ Bounds K edges v := by
  refine ⟨DirectedBounds.forget, ?_⟩
  rintro ⟨chain, valid⟩
  let P : Fin q → InPath K := fun j =>
    ⟨line (edges j).1 (edges j).2, (line_continuous _ _).continuousOn, segments j⟩
  refine ⟨orientChain chain ++ orientEdges P v, ?_⟩
  intro w test
  rw [append_eval, orientChain_eval chain test, orientEdges_eval P v test,
      valid _ (representative_test w)]
  exact (by decide : ∀ a b : Bool, b ⊕₂ (a ⊕₂ b) = a) _ _

/- Directed tests separate finite path chains coefficient by coefficient. -/

def pathIndicator (a p : Path) : Bool := by
  classical
  exact decide (Set.EqOn p a (Set.Icc 0 1))

theorem pathIndicator_true (a p : Path) :
    pathIndicator a p = true ↔ Set.EqOn p a (Set.Icc 0 1) := by
  classical
  exact decide_eq_true_eq.to_iff

theorem pathIndicator_test (a : Path) : DirectedTest (pathIndicator a) := by
  constructor
  intro p q h
  have e : pathIndicator a p = true ↔ pathIndicator a q = true := by
    rw [pathIndicator_true, pathIndicator_true]
    exact ⟨fun eq => h.symm.trans eq, fun eq => h.trans eq⟩
  exact (by decide : ∀ x y : Bool, (x = true ↔ y = true) → x = y) _ _ e

private theorem total_count (xs : List Path) (w : Path → Bool) :
    (total xs w).toNat = xs.countP w % 2 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [total, List.countP_cons]
    cases h : total xs w <;> rw [h] at ih <;> cases hp : w p <;>
      simp [addBit] at ih ⊢ <;> omega

private theorem masked_total (xs : List Path) (w f : Path → Bool) (b : Bool) :
    total xs (fun p => w p ⊕₂ (b && f p)) = total xs w ⊕₂ (b && total xs f) := by
  have shuffle : ∀ x y u v t : Bool,
      (x ⊕₂ (t && y)) ⊕₂ (u ⊕₂ (t && v)) = (x ⊕₂ u) ⊕₂ (t && (y ⊕₂ v)) := by
    decide
  induction xs with
  | nil => cases b <;> rfl
  | cons p xs ih =>
    rw [total, ih, total, total]
    exact shuffle _ _ _ _ _

private theorem zero_total (xs : List Path) (w : Path → Bool)
    (zero : ∀ p ∈ xs, w p = false) : total xs w = false := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [total, zero p (List.mem_cons_self _ _),
      ih (fun a ha => zero a (List.mem_cons_of_mem _ ha))]
    rfl

/-- Remove one entire equality class at a time, without changing the total. -/
private theorem vanish_on_support (xs : List Path)
    (counts : ∀ a, total xs (pathIndicator a) = false)
    (support : List Path) (w : Path → Bool) (test : DirectedTest w)
    (cover : ∀ p ∈ xs, w p = true → p ∈ support) : total xs w = false := by
  induction support generalizing w with
  | nil =>
    apply zero_total
    intro p hp
    cases h : w p
    · rfl
    · exact False.elim (List.not_mem_nil p (cover p hp h))
  | cons a support ih =>
    let rest := fun p => w p ⊕₂ (w a && pathIndicator a p)
    have rest_test : DirectedTest rest := by
      constructor
      intro p q h
      unfold rest
      rw [test.congr h, (pathIndicator_test a).congr h]
    have rest_cover : ∀ p ∈ xs, rest p = true → p ∈ support := by
      intro p hp h
      unfold rest at h
      cases eq : pathIndicator a p with
      | true =>
        rw [eq, test.congr ((pathIndicator_true a p).mp eq)] at h
        exact False.elim ((by decide : ∀ b : Bool, b ⊕₂ (b && true) ≠ true) _ h)
      | false =>
        rw [eq] at h
        have orig := (by decide : ∀ b t : Bool, b ⊕₂ (t && false) = true → b = true) _ _ h
        rcases List.mem_cons.mp (cover p hp orig) with same | mem
        · subst p
          have self := (pathIndicator_true a a).mpr (fun _ _ => rfl)
          rw [self] at eq
          contradiction
        · exact mem
    have val := ih rest rest_test rest_cover
    unfold rest at val
    rw [masked_total, counts a] at val
    exact (by decide : ∀ b t : Bool, b ⊕₂ (t && false) = false → b = false) _ _ val

/-- Equality against every directed test is coefficient equality in the finite
    mod-two path chain. Each coefficient counts exactly one restricted path. -/
theorem directed_tests_iff_counts (xs ys : List Path) :
    (∀ w, DirectedTest w → total xs w = total ys w) ↔
    ∀ a, xs.countP (pathIndicator a) % 2 = ys.countP (pathIndicator a) % 2 := by
  constructor
  · intro same a
    rw [← total_count, ← total_count, same _ (pathIndicator_test a)]
  · intro counts w test
    have zero : ∀ a, total (xs ++ ys) (pathIndicator a) = false := by
      intro a
      rw [append_eval]
      have eq := counts a
      rw [← total_count, ← total_count] at eq
      exact (by decide : ∀ x y : Bool, x.toNat = y.toNat → x ⊕₂ y = false) _ _ eq
    have van := vanish_on_support _ zero (xs ++ ys) w test (fun _ hp _ => hp)
    rw [append_eval] at van
    exact (by decide : ∀ a b : Bool, a ⊕₂ b = false → a = b) _ _ van

def directedSides : List (Simplex K) → List Path
  | [] => []
  | s :: chain => side s.map A B :: side s.map B C :: side s.map A C :: directedSides chain

def selectedPaths : {n : ℕ} → (Fin n → X × X) → (Fin n → Bool) → List Path
  | 0, _, _ => []
  | n+1, edges, v =>
    (if v (initial n) then [line (edges (initial n)).1 (edges (initial n)).2] else []) ++
    selectedPaths (fun j : Fin n => edges j.succ) (fun j => v j.succ)

theorem directedSides_eval (chain : List (Simplex K)) (w : Path → Bool) :
    total (directedSides chain) w = total chain (directedRim w) := by
  induction chain with
  | nil => rfl
  | cons s chain ih =>
    rw [directedSides, total, total, total, ih, total]
    unfold directedRim
    exact (by decide : ∀ a b c d : Bool,
      a ⊕₂ (b ⊕₂ (c ⊕₂ d)) = ((a ⊕₂ b) ⊕₂ c) ⊕₂ d) _ _ _ _

theorem selectedPaths_eval (edges : Fin q → X × X) (v : Fin q → Bool) (w : Path → Bool) :
    total (selectedPaths edges v) w = dot v (fun j => w (line (edges j).1 (edges j).2)) := by
  have evalIf (b : Bool) (p : Path) : total (if b then [p] else []) w = (b && w p) := by
    cases b
    · rfl
    · change w p ⊕₂ false = w p
      exact (by decide : ∀ x : Bool, x ⊕₂ false = x) _
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [selectedPaths, append_eval, evalIf, ih _ _]
    rfl

theorem directed_iff_counts (K : Set X) (edges : Fin q → X × X) (v : Fin q → Bool) :
    DirectedBounds K edges v ↔ ∃ chain : List (Simplex K), ∀ a : Path,
      (directedSides chain).countP (pathIndicator a) % 2 =
      (selectedPaths edges v).countP (pathIndicator a) % 2 := by
  unfold DirectedBounds
  apply exists_congr
  intro chain
  rw [← directed_tests_iff_counts]
  simp only [directedSides_eval, selectedPaths_eval]

/-- Direct interpretation of the reversal-invariant formulation as an ordinary
    mod-two singular chain bounding the selected directed straight edges. -/
theorem bounds_iff_counts (K : Set X) (edges : Fin q → X × X) (v : Fin q → Bool)
    (segments : ∀ j, Set.MapsTo (line (edges j).1 (edges j).2) (Set.Icc 0 1) K) :
    Bounds K edges v ↔ ∃ chain : List (Simplex K), ∀ a : Path,
      (directedSides chain).countP (pathIndicator a) % 2 =
      (selectedPaths edges v).countP (pathIndicator a) % 2 :=
  (directed_iff_bounds K edges v segments).symm.trans (directed_iff_counts K edges v)

#print axioms DirectedBounds.forget
#print axioms representative_test
#print axioms reversalPair_eval
#print axioms correction_eval
#print axioms orientChain_eval
#print axioms orientEdges_eval
#print axioms directed_iff_bounds
#print axioms directed_tests_iff_counts
#print axioms directed_iff_counts
#print axioms bounds_iff_counts

end
end PolyHex.Singular
