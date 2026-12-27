import Boundary
import Parity

/-!
# Necessary conditions from the incidence data of a hexahedral mesh

Each of H cells supplies six facet occurrences. Indices below I are interior
quadrilaterals and the next F indices are the prescribed boundary faces.
The edges of each quadrilateral belong to the interior or original block.
Both blocks use the same four slots. Repeated occurrences cancel modulo two.
-/

namespace PolyHex.Necessity

open PolyHex.Parity PolyHex.Boundary
local infixl:65 " ⊕₂ " => addBit

variable {H I F m n q r a d : Nat}

-- The two cell structures need only agree on which original edge vectors bound.
-- Here only the implication from input to output is needed.
def BoundaryTransfer
    (Ain : Fin r → Fin a → Bool) (Din : Fin r → Fin d → Bool)
    (Oin : Fin r → Fin q → Bool) (Aout : Fin m → Fin n → Bool)
    (Oout : Fin m → Fin q → Bool) : Prop :=
  ∀ t : List (Fin r), (∀ j, trace Ain t j = false) → (∀ j, trace Din t j = false) →
    ∃ s : List (Fin m), (∀ j, trace Aout s j = false) ∧
      (∀ j, trace Oout s j = trace Oin t j)

theorem bit_assoc : ∀ x y z : Bool,
    (x ⊕₂ y) ⊕₂ z = x ⊕₂ (y ⊕₂ z) := by decide

theorem bit_interchange : ∀ x y z w : Bool,
    (x ⊕₂ y) ⊕₂ (z ⊕₂ w) = (x ⊕₂ z) ⊕₂ (y ⊕₂ w) := by decide

theorem trace_append (M : Fin m → Fin n → Bool) (xs ys : List (Fin m)) (j : Fin n) :
    trace M (xs ++ ys) j = trace M xs j ⊕₂ trace M ys j := by
  unfold trace
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append, total, ih, total, bit_assoc]

def first (n : Nat) : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩

@[elab_as_elim] theorem index_cases {P : Fin (n+1) → Prop}
    (z : P (first n)) (s : ∀ i : Fin n, P i.succ) : ∀ i, P i
  | ⟨0, _⟩ => z
  | ⟨k+1, hk⟩ => s ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/- Double counting over finite index types, with multiplicities in Nat. -/
def countSum : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f (first n) + countSum (fun j : Fin n => f j.succ)

theorem count_congr (f g : Fin n → Nat) (eq : ∀ j, f j = g j) :
    countSum f = countSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (first n) + countSum (fun i : Fin n => f i.succ) =
      g (first n) + countSum (fun i : Fin n => g i.succ)
    rw [eq (first n), ih _ _ (fun i => eq i.succ)]

theorem count_zero (n : Nat) : countSum (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [countSum, ih]

theorem count_constant (n k : Nat) : countSum (fun _ : Fin n => k) = k * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [countSum, ih, Nat.mul_succ, Nat.add_comm]

theorem count_add (f g : Fin n → Nat) :
    countSum (fun j => f j + g j) = countSum f + countSum g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (first n) + g (first n) + countSum (fun j : Fin n => f j.succ + g j.succ) =
      f (first n) + countSum (fun j : Fin n => f j.succ) +
      (g (first n) + countSum (fun j : Fin n => g j.succ))
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (g (first n))]

theorem count_swap (f : Fin m → Fin n → Nat) :
    countSum (fun i => countSum (f i)) =
    countSum (fun j => countSum (fun i => f i j)) := by
  induction m with
  | zero => exact (count_zero n).symm
  | succ m ih =>
    change countSum (f (first m)) + countSum (fun i : Fin m => countSum (f i.succ)) =
      countSum (fun j => f (first m) j + countSum (fun i : Fin m => f i.succ j))
    rw [count_add (f (first m)), ih (fun i => f i.succ)]

/-- One occurrence contributes to exactly one row. -/
def hit (i j : Fin m) : Nat := if point i j then 1 else 0

theorem one_hit (i : Fin m) : countSum (hit i) = 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    refine index_cases ?_ ?_ i
    · change 1 + countSum (fun _ : Fin m => 0) = 1
      rw [count_zero]
    · intro k
      change 0 + countSum (hit k) = 1
      rw [Nat.zero_add, ih]

def occurrences (slot : Fin H → Fin 6 → Fin m) (j : Fin m) : Nat :=
  countSum fun c => countSum fun k => hit (slot c k) j

structure FacetIncidences (H I F : Nat) where
  slot : Fin H → Fin 6 → Fin (I+F)
  counts : ∀ j, occurrences slot j = if j.val < I then 2 else 1

theorem count_by_cells (slot : Fin H → Fin 6 → Fin m) :
    countSum (occurrences slot) = 6 * H := by
  unfold occurrences
  rw [count_swap (fun j c => countSum fun k => hit (slot c k) j)]
  refine (count_congr _ (fun _ : Fin H => 6) ?_).trans (count_constant H 6)
  intro c
  rw [count_swap (fun j k => hit (slot c k) j)]
  exact (count_congr _ (fun _ : Fin 6 => 1) (fun k => one_hit (slot c k))).trans rfl

private theorem threshold_succ (j I : Nat) :
    (if j.succ < I.succ then 2 else 1) = (if j < I then 2 else 1) := by
  cases Nat.decLt j I with
  | isTrue h => rw [if_pos (Nat.succ_lt_succ h), if_pos h]
  | isFalse h => rw [if_neg (fun h' => h (Nat.lt_of_succ_lt_succ h')), if_neg h]

theorem count_by_facets (I F : Nat) :
    countSum (fun j : Fin (I+F) => if j.val < I then 2 else 1) = 2*I + F := by
  induction I with
  | zero =>
    rw [Nat.zero_add]
    exact (count_constant F 1).trans (Nat.one_mul F)
  | succ I ih =>
    rw [Nat.succ_add, countSum]
    have h0 : (first (I + F)).val < I+1 := Nat.zero_lt_succ I
    rw [if_pos h0]
    have eq := count_congr
      (fun j : Fin (I+F) => if j.succ.val < I.succ then 2 else 1)
      (fun j => if j.val < I then 2 else 1) (fun j => threshold_succ j.val I)
    rw [eq, ih, Nat.mul_succ, Nat.add_assoc, Nat.add_left_comm 2]

theorem facet_double_count (inc : FacetIncidences H I F) : 6*H = 2*I + F :=
  (count_by_cells inc.slot).symm.trans
    ((count_congr _ _ inc.counts).trans (count_by_facets I F))

theorem even_faces (inc : FacetIncidences H I F) : F % 2 = 0 :=
  boundary_even H I F (facet_double_count inc)

/- Mod-two incidence of output quadrilaterals. -/

abbrev Edge (n q : Nat) := Sum (Fin n) (Fin q)

def interior : Edge n q → Fin n → Bool
  | .inl i => point i
  | .inr _ => fun _ => false

def original : Edge n q → Fin q → Bool
  | .inl _ => fun _ => false
  | .inr i => point i

def fourSlots : List (Fin 4) :=
  [first 3, (first 2).succ, (first 1).succ.succ, (first 0).succ.succ.succ]

/-- Each row is the mod-two incidence of four edge occurrences, with no
    restriction on how many of the four are original boundary edges. -/
def FourEdges (A : Fin m → Fin n → Bool) (O : Fin m → Fin q → Bool) : Prop :=
  ∀ i, ∃ side : Fin 4 → Edge n q,
    (∀ e, A i e = trace (fun j => interior (side j)) fourSlots e) ∧
    (∀ e, O i e = trace (fun j => original (side j)) fourSlots e)

def noDiagonals (m : Nat) : Fin m → Fin 0 → Bool := fun _ _ => false

theorem parity_of_zero (v : Fin n → Bool) (h : ∀ j, v j = false) : parity v = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change v (first n) ⊕₂ parity (fun j : Fin n => v j.succ) = false
    rw [h, ih _ (fun j => h j.succ)]
    rfl

theorem parity_congr (f g : Fin n → Bool) (h : ∀ j, f j = g j) :
    parity f = parity g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change f (first n) ⊕₂ parity (fun j : Fin n => f j.succ) =
      g (first n) ⊕₂ parity (fun j : Fin n => g j.succ)
    rw [h (first n), ih _ _ (fun j => h j.succ)]

theorem total_congr {α : Type} (rows : List α) (f g : α → Bool) (h : ∀ j, f j = g j) :
    total rows f = total rows g := by
  induction rows with
  | nil => rfl
  | cons i is ih => rw [total, total, h, ih]

theorem total_add {α : Type} (rows : List α) (f g : α → Bool) :
    total rows (fun j => f j ⊕₂ g j) = total rows f ⊕₂ total rows g := by
  induction rows with
  | nil => rfl
  | cons i is ih =>
    change (f i ⊕₂ g i) ⊕₂ total is (fun j => f j ⊕₂ g j) =
      (f i ⊕₂ total is f) ⊕₂ (g i ⊕₂ total is g)
    rw [ih, bit_interchange]

theorem single_occurrence (e : Edge n q) :
    parity (interior e) ⊕₂ parity (original e) = true := by
  cases e with
  | inl j =>
    change parity (point j) ⊕₂ parity (fun _ : Fin q => false) = true
    rw [parity_point, parity_of_zero _ (fun _ => rfl)]
    rfl
  | inr j =>
    change parity (fun _ : Fin n => false) ⊕₂ parity (point j) = true
    rw [parity_point, parity_of_zero _ (fun _ => rfl)]
    rfl

private theorem eq_of_xor_zero : ∀ x y : Bool, x ⊕₂ y = false → x = y := by decide

/-- The all-one edge valuation evaluates to zero on each output face. -/
theorem quad_balance (A : Fin m → Fin n → Bool) (O : Fin m → Fin q → Bool)
    (shape : FourEdges A O) (i : Fin m) : rhs A i = rhs O i := by
  obtain ⟨side, ha, ho⟩ := shape i
  apply eq_of_xor_zero
  unfold rhs
  rw [parity_congr _ _ ha, parity_congr _ _ ho, parity_trace, parity_trace, ← total_add]
  exact total_congr fourSlots _ (fun _ => true) (fun j => single_occurrence (side j))

theorem dot_ones (v : Fin n → Bool) :
    dot v (fun _ => true) = parity v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (v (first n) && true) ⊕₂ dot (fun j : Fin n => v j.succ) (fun _ => true) =
      v (first n) ⊕₂ parity (fun j : Fin n => v j.succ)
    rw [ih]
    cases v (first n) <;> rfl

/-- No coherent choice of vertex labels is needed. -/
theorem all_ones_solution (A : Fin m → Fin n → Bool) (O : Fin m → Fin q → Bool)
    (shape : FourEdges A O) : Solvable A (rhs O) :=
  ⟨fun _ => true, fun i => (dot_ones (A i)).trans (quad_balance A O shape i)⟩

/-- The balance is preserved under arbitrary mod-two sums, including the
    empty chain and repeated faces. -/
theorem output_chain_balance (A : Fin m → Fin n → Bool) (O : Fin m → Fin q → Bool)
    (shape : FourEdges A O) (rows : List (Fin m)) :
    parity (trace A rows) = parity (trace O rows) := by
  rw [parity_trace, parity_trace]
  exact total_congr rows _ _ (quad_balance A O shape)

theorem output_boundary_even (A : Fin m → Fin n → Bool) (O : Fin m → Fin q → Bool)
    (shape : FourEdges A O) (rows : List (Fin m))
    (cancel : ∀ j, trace A rows j = false) : parity (trace O rows) = false :=
  (output_chain_balance A O shape rows).symm.trans (parity_of_zero _ cancel)

theorem no_odd_output_boundary (A : Fin m → Fin n → Bool) (O : Fin m → Fin q → Bool)
    (shape : FourEdges A O) :
    ¬ OddOriginalBoundary A (noDiagonals m) O := by
  rintro ⟨rows, cancel, _, odd⟩
  have even := output_boundary_even A O shape rows cancel
  rw [even] at odd
  contradiction

/-- The two necessary conditions in the cellular presentation of the output. -/
theorem finite_necessity (inc : FacetIncidences H I F)
    (A : Fin (I+F) → Fin n → Bool) (O : Fin (I+F) → Fin q → Bool)
    (shape : FourEdges A O) :
    F % 2 = 0 ∧ ¬ OddOriginalBoundary A (noDiagonals (I+F)) O :=
  ⟨even_faces inc, no_odd_output_boundary A O shape⟩

theorem no_odd_input_boundary
    (Ain : Fin r → Fin a → Bool) (Din : Fin r → Fin d → Bool)
    (Oin : Fin r → Fin q → Bool) (Aout : Fin m → Fin n → Bool)
    (Oout : Fin m → Fin q → Bool) (shape : FourEdges Aout Oout)
    (transfer : BoundaryTransfer Ain Din Oin Aout Oout) :
    ¬ OddOriginalBoundary Ain Din Oin := by
  rintro ⟨rows, cancelA, cancelD, odd⟩
  obtain ⟨s, cancel, same⟩ := transfer rows cancelA cancelD
  have even := output_boundary_even Aout Oout shape s cancel
  rw [parity_congr _ _ same, odd] at even
  contradiction

/-- Moving from the output cells to the input triangulation uses exactly
    one direction of boundary transfer, with original edge indices fixed. -/
theorem finite_input_necessity (inc : FacetIncidences H I F)
    (Ain : Fin r → Fin a → Bool) (Din : Fin r → Fin d → Bool)
    (Oin : Fin r → Fin q → Bool) (Aout : Fin (I+F) → Fin n → Bool)
    (Oout : Fin (I+F) → Fin q → Bool) (shape : FourEdges Aout Oout)
    (transfer : BoundaryTransfer Ain Din Oin Aout Oout) :
    F % 2 = 0 ∧ ¬ OddOriginalBoundary Ain Din Oin :=
  ⟨even_faces inc, no_odd_input_boundary Ain Din Oin Aout Oout shape transfer⟩

#print axioms trace_append
#print axioms count_by_cells
#print axioms count_by_facets
#print axioms facet_double_count
#print axioms even_faces
#print axioms quad_balance
#print axioms all_ones_solution
#print axioms output_chain_balance
#print axioms output_boundary_even
#print axioms no_odd_output_boundary
#print axioms finite_necessity
#print axioms no_odd_input_boundary
#print axioms finite_input_necessity

end PolyHex.Necessity
