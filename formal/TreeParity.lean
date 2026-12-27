import DualTree

/-!
# Selecting tree edges with prescribed degree parity

Represent an edge by its child, omitting the root. Toggling the edges
of a root path changes the parity only at the two ends, counted with
multiplicity. After processing every marked vertex the extra contribution
at the root vanishes because the number of marks is even.
-/
namespace PolyHex.TreeParity
open Set
open scoped Classical

variable {V : Type}

private noncomputable def bit (x y : V) : ℕ := if x = y then 1 else 0

private noncomputable def tally (parent : V → V) (E : Set V) (i : V) : ℕ :=
  {j | j ∈ E ∧ parent j = i}.ncard + (if i ∈ E then 1 else 0)

private theorem tally_insert [Finite V] (parent : V → V) {E : Set V} {k : V}
    (fresh : k ∉ E) (i : V) :
    tally parent (insert k E) i = tally parent E i + bit i k + bit i (parent k) := by
  let A := {j | j ∈ E ∧ parent j = i}
  have ch : {j | j ∈ insert k E ∧ parent j = i}.ncard = A.ncard + bit i (parent k) := by
    by_cases eq : i = parent k
    · have same : {j | j ∈ insert k E ∧ parent j = i} = insert k A := by
        ext j
        simp only [A,mem_setOf_eq,mem_insert_iff]
        constructor
        · rintro ⟨h,hj⟩
          exact h.imp_right (fun x => ⟨x,hj⟩)
        · rintro (rfl|h)
          · exact ⟨Or.inl rfl,eq.symm⟩
          · exact ⟨Or.inr h.1,h.2⟩
      have miss : k ∉ A := fun h => fresh h.1
      rw [same,ncard_insert_of_not_mem miss,bit,if_pos eq]
    · have same : {j | j ∈ insert k E ∧ parent j = i} = A := by
        ext j
        simp only [A,mem_setOf_eq,mem_insert_iff]
        constructor
        · rintro ⟨rfl|h,hj⟩
          · exact (eq hj.symm).elim
          · exact ⟨h,hj⟩
        · exact fun h => ⟨Or.inr h.1,h.2⟩
      rw [same,bit,if_neg eq,add_zero]
  rw [tally,tally,ch]
  unfold A
  by_cases e : i = k
  · subst i
    simp [fresh,bit]
    omega
  · simp [e,bit]
    omega

private theorem edge_toggle [Finite V] (root : V) (parent : V → V) (k : V)
    (ne : k ≠ root) (E : Set V) (skip : root ∉ E) :
    ∃ D : Set V, root ∉ D ∧ ∀ i, tally parent D i % 2 =
      (tally parent E i + bit i k + bit i (parent k)) % 2 := by
  by_cases h : k ∈ E
  · refine ⟨E \ {k},fun hx => skip hx.1,?_⟩
    intro i
    have miss : k ∉ E \ {k} := fun hx => hx.2 rfl
    have eq := tally_insert parent miss i
    rw [insert_diff_singleton,insert_eq_of_mem h] at eq
    omega
  · exact ⟨insert k E,fun hx => (mem_insert_iff.mp hx).elim ne.symm skip,
      fun i => congrArg (· % 2) (tally_insert parent h i)⟩

/-- Toggle the unique upward walk by induction on depth. -/
private theorem path_toggle [Finite V] (root : V) (parent : V → V) (depth : V → ℕ)
    (desc : ∀ i, i ≠ root → depth (parent i) + 1 = depth i)
    (E : Set V) (skip : root ∉ E) (k : V) :
    ∃ D : Set V, root ∉ D ∧ ∀ i, tally parent D i % 2 =
      (tally parent E i + bit i k + bit i root) % 2 := by
  generalize eq : depth k = n
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases ne : k = root
    · subst k
      exact ⟨E,skip,fun i => by omega⟩
    have lt : depth (parent k) < n := by
      have e := desc k ne
      omega
    obtain ⟨C,hc,before⟩ := ih _ lt (parent k) rfl
    obtain ⟨D,hd,after⟩ := edge_toggle root parent k ne C hc
    refine ⟨D,hd,fun i => ?_⟩
    have u := before i
    have v := after i
    omega

private theorem select_aux [Finite V] (root : V) (parent : V → V) (depth : V → ℕ)
    (desc : ∀ i, i ≠ root → depth (parent i) + 1 = depth i) (L : Set V) :
    ∃ E : Set V, root ∉ E ∧ ∀ i, tally parent E i % 2 =
      ((if i ∈ L then 1 else 0) + (if i = root then L.ncard else 0)) % 2 := by
  refine (toFinite L).induction_on (C:=fun M =>
    ∃ E : Set V, root ∉ E ∧ ∀ i, tally parent E i % 2 =
      ((if i ∈ M then 1 else 0) + (if i = root then M.ncard else 0)) % 2) ?_ ?_
  · exact ⟨∅,by simp,fun i => by simp [tally]⟩
  · intro k S fresh fin ih
    obtain ⟨E,skip,old⟩ := ih
    obtain ⟨D,hd,step⟩ := path_toggle root parent depth desc E skip k
    refine ⟨D,hd,fun i => ?_⟩
    rw [ncard_insert_of_not_mem fresh fin]
    have h := old i
    have a := step i
    by_cases e : i = k
    · subst i
      simp only [bit,fresh,mem_insert_iff,true_or,if_false,if_true] at a h ⊢
      by_cases f : k = root
      · simp only [if_pos f] at a h ⊢
        omega
      · simp only [if_neg f] at a h ⊢
        omega
    · simp only [bit,mem_insert_iff,e,false_or,if_false] at a ⊢
      by_cases f : i = root
      · simp only [if_pos f] at a h ⊢
        omega
      · simp only [if_neg f] at a h ⊢
        omega

/-- Incoming and outgoing neighbors are disjoint because the parent
    relation admits no two-cycle. -/
private theorem neighbor_count [Finite V] (root : V) (parent : V → V) (depth : V → ℕ)
    (fixed : parent root = root)
    (desc : ∀ i, i ≠ root → depth (parent i) + 1 = depth i)
    {E : Set V} (skip : root ∉ E) (i : V) :
    Nat.card {j : V // (j ∈ E ∧ parent j = i) ∨ (i ∈ E ∧ parent i = j)} =
      tally parent E i := by
  let A := {j | j ∈ E ∧ parent j = i}
  let B := {j | i ∈ E ∧ parent i = j}
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    rintro j ⟨hj,pj⟩ ⟨hi,pi⟩
    have nr : i ≠ root := by
      intro eq
      rw [eq,fixed] at pi
      exact skip (pi.symm ▸ hj)
    have no : j ≠ root := fun eq => skip (eq ▸ hj)
    have u := desc i nr
    have v := desc j no
    rw [pi] at u
    rw [pj] at v
    omega
  have up : B.ncard = if i ∈ E then 1 else 0 := by
    by_cases h : i ∈ E
    · have eq : B = {parent i} := by ext j; simp [B,h,eq_comm]
      rw [eq,ncard_singleton,if_pos h]
    · have eq : B = ∅ := by ext j; simp [B,h]
      rw [eq,ncard_empty,if_neg h]
  change Nat.card ↥(A ∪ B) = _
  rw [Nat.card_coe_set_eq,ncard_union_eq dis,up]
  rfl

theorem select [Finite V] (root : V) (parent : V → V) (depth : V → ℕ)
    (fixed : parent root = root)
    (desc : ∀ i, i ≠ root → depth (parent i) + 1 = depth i)
    (L : Set V) (even : Nat.card L % 2 = 0) :
    ∃ E : Set V, root ∉ E ∧ ∀ i,
      Nat.card {j : V // (j ∈ E ∧ parent j = i) ∨ (i ∈ E ∧ parent i = j)} % 2 =
        if i ∈ L then 1 else 0 := by
  obtain ⟨E,skip,parity⟩ := select_aux root parent depth desc L
  refine ⟨E,skip,fun i => ?_⟩
  rw [neighbor_count root parent depth fixed desc skip i,parity]
  rw [Nat.card_coe_set_eq] at even
  split_ifs <;> omega

#print axioms select

end PolyHex.TreeParity
