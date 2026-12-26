import Std

/-!
  Finite parity equations for the prescribed-boundary mesh argument.

  A row records an incidence vector on the unknown edges and a right-hand
  side obtained by summing the prescribed edge values. A certificate is
  a finite list of original rows, with multiplicities read modulo two.
  The correspondence between a sum of triangle rows and a bounding chain
  in a particular triangulation is a separate geometric/topological step.
-/

namespace PolyHex.Parity

def addBit (x y : Bool) : Bool := if x then !y else y

local infixl:65 " ⊕₂ " => addBit

private theorem assocBit : ∀ a b c : Bool,
    (a ⊕₂ b) ⊕₂ c = a ⊕₂ (b ⊕₂ c) := by decide

private theorem interchange : ∀ a b c d : Bool,
    (a ⊕₂ b) ⊕₂ (c ⊕₂ d) = (a ⊕₂ c) ⊕₂ (b ⊕₂ d) := by decide

private theorem distribute : ∀ a b c : Bool,
    ((a ⊕₂ b) && c) = (a && c) ⊕₂ (b && c) := by decide

/-- The sum of values at a list of indices in the field with two elements. -/
def total {ι : Type} : List ι → (ι → Bool) → Bool
  | [], _ => false
  | i :: is, f => f i ⊕₂ total is f

private theorem total_zero {ι : Type} (is : List ι) (f : ι → Bool)
    (h : ∀ i, f i = false) : total is f = false := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [total, h i, ih]; rfl

private theorem total_congr {ι : Type} (is : List ι) (f g : ι → Bool)
    (h : ∀ i, f i = g i) : total is f = total is g := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [total, total, h i, ih]

private theorem total_append {ι : Type} (xs ys : List ι) (f : ι → Bool) :
    total (xs ++ ys) f = total xs f ⊕₂ total ys f := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.cons_append, total, ih, total, assocBit]

private theorem total_add {ι : Type} (xs : List ι) (f g : ι → Bool) :
    total xs (fun i => f i ⊕₂ g i) = total xs f ⊕₂ total xs g := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [total, ih, total, total, interchange]

private theorem total_mul {ι : Type} (xs : List ι) (f : ι → Bool) (v : Bool) :
    (total xs f && v) = total xs (fun i => f i && v) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [total, distribute, ih, total]

/- Explicit zero and successor cases keep the finite-index proofs elementary. -/
private def firstCol (n : Nat) : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩

@[elab_as_elim] private theorem column_cases {n : Nat} {motive : Fin (n+1) → Prop}
    (h₀ : motive (firstCol n)) (hs : ∀ j : Fin n, motive j.succ) :
    ∀ j : Fin (n+1), motive j
  | ⟨0, _⟩ => h₀
  | ⟨k+1, hk⟩ => hs ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Scalar product over the bits, in increasing order of column index. -/
def dot : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => false
  | n + 1, a, x =>
      (a (firstCol n) && x (firstCol n)) ⊕₂
        dot (fun j : Fin n => a j.succ) (fun j => x j.succ)

private theorem dot_zero {n : Nat} : ∀ a x : Fin n → Bool,
    (∀ j, a j = false) → dot a x = false := by
  induction n with
  | zero => intro a x h; rfl
  | succ n ih =>
    intro a x h
    rw [dot, h (firstCol n), ih _ _ (fun j => h j.succ)]
    rfl

private theorem dot_total {ι : Type} {n : Nat} (rows : List ι) :
    ∀ (A : ι → Fin n → Bool) (x : Fin n → Bool),
    dot (fun j => total rows (fun i => A i j)) x =
      total rows (fun i => dot (A i) x) := by
  induction n with
  | zero => intro A x; exact (total_zero rows _ (fun _ => rfl)).symm
  | succ n ih =>
    intro A x
    rw [dot, total_mul, ih (fun i j => A i j.succ)]
    exact (total_add rows (fun i => A i (firstCol n) && x (firstCol n))
      (fun i => dot (fun j : Fin n => A i j.succ) (fun j => x j.succ))).symm

def Solvable {m n : Nat} (A : Fin m → Fin n → Bool) (b : Fin m → Bool) : Prop :=
  ∃ x : Fin n → Bool, ∀ i, dot (A i) x = b i

/-- Both parts of this certificate can be checked by finite XOR sums. -/
def OddCertificate {m n : Nat} (A : Fin m → Fin n → Bool) (b : Fin m → Bool)
    (rows : List (Fin m)) : Prop :=
  (∀ j, total rows (fun i => A i j) = false) ∧ total rows b = true

theorem certificate_sound {m n : Nat} (A : Fin m → Fin n → Bool)
    (b : Fin m → Bool) (rows : List (Fin m)) (h : OddCertificate A b rows) :
    ¬ Solvable A b := by
  rintro ⟨x, hx⟩
  have hzero := dot_zero (fun j => total rows (fun i => A i j)) x h.1
  rw [dot_total, total_congr rows _ b hx, h.2] at hzero
  contradiction

/- Search a column for a pivot. The proof also covers the empty matrix. -/
private theorem empty_or_pivot {m : Nat} : ∀ c : Fin m → Bool,
    (∀ i, c i = false) ∨ ∃ i, c i = true := by
  induction m with
  | zero => intro c; exact Or.inl (fun i => Fin.elim0 i)
  | succ m ih =>
    intro c
    cases h : c (firstCol m) with
    | true => exact Or.inr ⟨firstCol m, h⟩
    | false =>
      rcases ih (fun i => c i.succ) with htail | ⟨i, hi⟩
      · exact Or.inl (fun i => column_cases h htail i)
      · exact Or.inr ⟨i.succ, hi⟩

/- Use a singleton pivot row when the column is nonzero, and the empty
   sum otherwise. The latter gives the free variable the value zero. -/
private theorem pivot_sum {m : Nat} (c : Fin m → Bool) :
    ∃ w : List (Fin m), ∀ i, c i = true → total w c = true := by
  rcases empty_or_pivot c with hz | ⟨p, hp⟩
  · refine ⟨[], ?_⟩
    intro i hi
    rw [hz i] at hi
    contradiction
  · refine ⟨[p], ?_⟩
    intro _ _
    rw [total, hp]
    rfl

private def changeRow {ι : Type} (c : ι → Bool) (w : List ι) (i : ι) : List ι :=
  i :: (if c i then w else [])

private theorem changed_value {ι : Type} (c : ι → Bool) (w : List ι)
    (i : ι) (f : ι → Bool) :
    total (changeRow c w i) f = f i ⊕₂ (c i && total w f) := by
  unfold changeRow
  cases c i <;> rfl

private theorem leading_zero {ι : Type} (c : ι → Bool) (w : List ι)
    (hw : ∀ i, c i = true → total w c = true) (i : ι) :
    total (changeRow c w i) c = false := by
  rw [changed_value]
  cases hi : c i with
  | false => rfl
  | true => rw [hw i hi]; rfl

/- Expand a certificate for the reduced system back to original row indices. -/
private def expand {ι : Type} (r : ι → List ι) : List ι → List ι
  | [] => []
  | i :: is => r i ++ expand r is

private theorem total_expand {ι : Type} (r : ι → List ι) (is : List ι)
    (f : ι → Bool) :
    total (expand r is) f = total is (fun i => total (r i) f) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [expand, total_append, ih, total]

private theorem recover_bit : ∀ c d b p q : Bool,
    d ⊕₂ (c && p) = b ⊕₂ (c && q) → (c && (p ⊕₂ q)) ⊕₂ d = b := by decide

private def prepend {n : Nat} (v : Bool) (x : Fin n → Bool) : Fin (n+1) → Bool
  | ⟨0, _⟩ => v
  | ⟨j+1, h⟩ => x ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- Eliminate one variable at a time. Either extend a solution by the
    pivot equation or lift a contradiction by the same row operations. -/
theorem solution_or_certificate {m n : Nat} :
    ∀ (A : Fin m → Fin n → Bool) (b : Fin m → Bool),
    Solvable A b ∨ ∃ rows, OddCertificate A b rows := by
  induction n with
  | zero =>
    intro A b
    rcases empty_or_pivot b with hz | ⟨i, hi⟩
    · exact Or.inl ⟨fun _ => false, fun i => (hz i).symm⟩
    · right
      refine ⟨[i], fun j => Fin.elim0 j, ?_⟩
      rw [total, hi]
      rfl
  | succ n ih =>
    intro A b
    let c := fun i => A i (firstCol n)
    let C := fun i (j : Fin n) => A i j.succ
    obtain ⟨w, hw⟩ := pivot_sum c
    let R := changeRow c w
    let D := fun i (j : Fin n) => total (R i) (fun k => C k j)
    let d := fun i => total (R i) b
    rcases ih D d with ⟨y, hy⟩ | ⟨rows, hA, hb⟩
    · left
      let v := total w (fun k => dot (C k) y) ⊕₂ total w b
      refine ⟨prepend v y, ?_⟩
      intro i
      have h := hy i
      change dot (fun j => total (changeRow c w i) (fun k => C k j)) y =
        total (changeRow c w i) b at h
      rw [dot_total, changed_value, changed_value] at h
      change (c i && v) ⊕₂ dot (C i) y = b i
      exact recover_bit _ _ _ _ _ h
    · right
      refine ⟨expand R rows, ?_, ?_⟩
      · intro j
        refine column_cases ?_ ?_ j
        · change total (expand R rows) c = false
          rw [total_expand]
          exact total_zero rows _ (leading_zero c w hw)
        · intro k
          rw [total_expand]
          exact hA k
      · rw [total_expand]
        exact hb

theorem solvable_iff_no_odd_certificate {m n : Nat}
    (A : Fin m → Fin n → Bool) (b : Fin m → Bool) :
    Solvable A b ↔ ¬ ∃ rows, OddCertificate A b rows := by
  constructor
  · rintro hs ⟨rows, hc⟩
    exact certificate_sound A b rows hc hs
  · intro hn
    exact (solution_or_certificate A b).resolve_right hn

private theorem skip_two (x : Nat) : (x + 2) % 2 = x % 2 := by
  rw [Nat.mod_eq_sub_mod (show 2 ≤ x + 2 from Nat.le_add_left 2 x)]
  rfl

private theorem skip_pairs (k x : Nat) : (2 * k + x) % 2 = x % 2 := by
  induction k with
  | zero => rw [Nat.mul_zero, Nat.zero_add]
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_assoc, Nat.add_comm 2 x, ← Nat.add_assoc, skip_two, ih]

/-- The double count of facet incidences forces an even boundary size. -/
theorem boundary_even (H I F : Nat) (h : 6 * H = 2 * I + F) :
    F % 2 = 0 := by
  have six : ∀ n : Nat, (6 * n) % 2 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ]
      change (((6 * n + 2) + 2) + 2) % 2 = 0
      rw [skip_two, skip_two, skip_two, ih]
  have hzero := six H
  rw [h, skip_pairs] at hzero
  exact hzero

private theorem label_bit : ∀ a b c t : Bool,
    a ⊕₂ b ⊕₂ c = false → b = (t ⊕₂ a) ⊕₂ (t ⊕₂ c) := by decide

private theorem base_bit : ∀ a t : Bool,
    a ⊕₂ a ⊕₂ a = false → t ⊕₂ a = t := by decide

/-- On a simplex, extend a prescribed label at one base vertex. Repeated
    vertices are allowed in the hypothesis, with loop values zero. -/
theorem labels_on_simplex {V : Type} (p : V → V → Bool) (o : V)
    (h : ∀ x y, p o x ⊕₂ p x y ⊕₂ p o y = false) (seed : Bool) :
    ∃ l : V → Bool, l o = seed ∧ ∀ x y, p x y = l x ⊕₂ l y := by
  refine ⟨fun v => seed ⊕₂ p o v, base_bit _ _ (h o o), ?_⟩
  intro x y
  exact label_bit _ _ _ _ (h x y)

private theorem align_bit : ∀ a b c d : Bool,
    a ⊕₂ b = c ⊕₂ d → d = b ⊕₂ (a ⊕₂ c) := by decide

/-- Two labelings inducing the same edge values on a shared face agree
    up to a single simultaneous reversal. -/
theorem labels_agree_up_to_flip {V : Type} (l r : V → Bool) (o : V)
    (h : ∀ v, l o ⊕₂ l v = r o ⊕₂ r v) :
    ∃ flip : Bool, ∀ v, r v = l v ⊕₂ flip := by
  exact ⟨l o ⊕₂ r o, fun v => align_bit _ _ _ _ (h v)⟩

/-- Moving the marked vertex changes the phase by its edge value.
    Corresponding columns therefore retain their labels. -/
theorem phase_transport : ∀ a b phase column : Bool,
    b ⊕₂ (phase ⊕₂ (a ⊕₂ b)) ⊕₂ column = a ⊕₂ phase ⊕₂ column := by decide

#print axioms certificate_sound
#print axioms solution_or_certificate
#print axioms solvable_iff_no_odd_certificate
#print axioms boundary_even
#print axioms labels_on_simplex
#print axioms labels_agree_up_to_flip
#print axioms phase_transport

end PolyHex.Parity
