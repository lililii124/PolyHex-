import Parity

/-!
  Elimination of temporary diagonals in the finite incidence model.
  Rows are triangles. The column blocks A, D and O represent unknown
  edges, temporary diagonals and original edges. Their prescribed values
  on D and O are zero and one, respectively.
-/

namespace PolyHex.Boundary

open PolyHex.Parity
local infixl:65 " ⊕₂ " => addBit

private def first (n : Nat) : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩

@[elab_as_elim] private theorem split_index {n : Nat} {P : Fin (n+1) → Prop}
    (z : P (first n)) (s : ∀ i : Fin n, P i.succ) : ∀ i, P i
  | ⟨0, _⟩ => z
  | ⟨k+1, h⟩ => s ⟨k, Nat.lt_of_succ_lt_succ h⟩

private def equalNat : Nat → Nat → Bool
  | 0, 0 => true
  | 0, _+1 => false
  | _+1, 0 => false
  | i+1, j+1 => equalNat i j

/-- The singleton incidence vector of a single edge. -/
def point {n : Nat} (i j : Fin n) := equalNat i.val j.val

/-- Sum every coordinate, once each, in the field with two elements. -/
def parity : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | n+1, v => v (first n) ⊕₂ parity (fun j : Fin n => v j.succ)

private theorem parity_zero {n : Nat} : parity (fun _ : Fin n => false) = false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [parity, ih]; rfl

private theorem parity_congr {n : Nat} : ∀ f g : Fin n → Bool,
    (∀ i, f i = g i) → parity f = parity g := by
  induction n with
  | zero => intro f g h; rfl
  | succ n ih =>
    intro f g h
    change f (first n) ⊕₂ parity (fun j : Fin n => f j.succ) =
      g (first n) ⊕₂ parity (fun j : Fin n => g j.succ)
    rw [h (first n), ih _ _ (fun i => h i.succ)]

private theorem shuffle : ∀ a b c d : Bool,
    (a ⊕₂ b) ⊕₂ (c ⊕₂ d) = (a ⊕₂ c) ⊕₂ (b ⊕₂ d) := by decide

private theorem parity_add {n : Nat} : ∀ f g : Fin n → Bool,
    parity (fun i => f i ⊕₂ g i) = parity f ⊕₂ parity g := by
  induction n with
  | zero => intro f g; rfl
  | succ n ih =>
    intro f g
    rw [parity, ih (fun i => f i.succ) (fun i => g i.succ), shuffle]
    rfl

theorem parity_point {n : Nat} : ∀ i : Fin n, parity (point i) = true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    intro i
    refine split_index ?_ ?_ i
    · rw [parity]
      change true ⊕₂ parity (fun _ : Fin n => false) = true
      rw [parity_zero]
      rfl
    · intro k
      exact ih k

theorem parity_pair {q : Nat} (x y : Fin q) (v : Fin q → Bool)
    (h : ∀ e, v e = point x e ⊕₂ point y e) : parity v = false := by
  rw [parity_congr v _ h, parity_add, parity_point, parity_point]
  rfl

variable {m n d q : Nat}

/-- A list represents a mod-two triangle chain. Multiplicities cancel in pairs. -/
def trace (M : Fin m → Fin n → Bool) (rows : List (Fin m)) (j : Fin n) : Bool :=
  total rows (fun i => M i j)

def rhs (O : Fin m → Fin q → Bool) (i : Fin m) : Bool := parity (O i)

theorem parity_trace (O : Fin m → Fin q → Bool) (rows : List (Fin m)) :
    parity (trace O rows) = total rows (rhs O) := by
  induction rows with
  | nil => exact parity_zero
  | cons i rows ih =>
    change parity (fun e => O i e ⊕₂ trace O rows e) = rhs O i ⊕₂ total rows (rhs O)
    rw [parity_add, ih]
    rfl

/-- Clear every diagonal by adding its chosen boundary triangle as needed.
    This preserves *all* unknown-edge coefficients and the prescribed sum. -/
theorem clear_diagonals (A : Fin m → Fin n → Bool) (b : Fin m → Bool)
    (rows : List (Fin m)) :
    ∀ (D : Fin m → Fin d → Bool) (t : Fin d → Fin m),
    (∀ j e, A (t j) e = false) →
    (∀ j k, D (t j) k = point j k) →
    (∀ j, b (t j) = false) →
    ∃ out : List (Fin m),
      (∀ e, trace A out e = trace A rows e) ∧
      (∀ k, trace D out k = false) ∧ total out b = total rows b := by
  induction d with
  | zero =>
    intro D t ha hd hb
    exact ⟨rows, fun _ => rfl, fun k => Fin.elim0 k, rfl⟩
  | succ d ih =>
    intro D t ha hd hb
    obtain ⟨s, sa, sd, sb⟩ := ih (fun i j => D i j.succ) (fun j => t j.succ)
      (fun j => ha j.succ) (fun j k => hd j.succ k.succ) (fun j => hb j.succ)
    cases h : trace D s (first d) with
    | false =>
      exact ⟨s, sa, fun k => split_index h (fun j => sd j) k, sb⟩
    | true =>
      refine ⟨t (first d) :: s, ?_, ?_, ?_⟩
      · intro e
        change A (t (first d)) e ⊕₂ trace A s e = trace A rows e
        rw [ha, sa]
        rfl
      · intro k
        change D (t (first d)) k ⊕₂ trace D s k = false
        rw [hd]
        refine split_index ?_ ?_ k
        · rw [h]; rfl
        · intro j
          exact sd j
      · rw [total, hb, sb]
        rfl

/-- A two-chain whose boundary has no unknowns or diagonals and an odd
    number of surviving original edges. No topological hypotheses enter
    the definition. -/
def OddOriginalBoundary (A : Fin m → Fin n → Bool)
    (D : Fin m → Fin d → Bool) (O : Fin m → Fin q → Bool) : Prop :=
  ∃ rows : List (Fin m), (∀ e, trace A rows e = false) ∧
    (∀ j, trace D rows j = false) ∧ parity (trace O rows) = true

/-- Each diagonal has an incident half-face using just that diagonal and
    two original edges. No assumption about solvability is required. -/
theorem solvable_iff_no_odd_original_boundary (A : Fin m → Fin n → Bool)
    (D : Fin m → Fin d → Bool) (O : Fin m → Fin q → Bool) (t : Fin d → Fin m)
    (ha : ∀ j e, A (t j) e = false)
    (hd : ∀ j k, D (t j) k = point j k)
    (ho : ∀ j, ∃ x y : Fin q, ∀ e, O (t j) e = point x e ⊕₂ point y e) :
    Solvable A (rhs O) ↔ ¬ OddOriginalBoundary A D O := by
  refine (solvable_iff_no_odd_certificate A (rhs O)).trans ?_
  constructor
  · rintro h ⟨rows, hz, _, hodd⟩
    rw [parity_trace] at hodd
    exact h ⟨rows, hz, hodd⟩
  · rintro h ⟨rows, hz, hodd⟩
    have hb : ∀ j, rhs O (t j) = false := by
      intro j
      obtain ⟨x, y, hxy⟩ := ho j
      exact parity_pair x y (O (t j)) hxy
    obtain ⟨out, same, clean, kept⟩ :=
      clear_diagonals A (rhs O) rows D t ha hd hb
    exact h ⟨out, fun e => (same e).trans (hz e), clean,
      (parity_trace O out).trans (kept.trans hodd)⟩

#print axioms parity_point
#print axioms parity_pair
#print axioms parity_trace
#print axioms clear_diagonals
#print axioms solvable_iff_no_odd_original_boundary

end PolyHex.Boundary
