import Std

/-!
  Distinct base edges for the pyramids of Section 3.

  Only two of each face's four slots are needed. Contract the two names
  in the first row, solve the smaller instance, and choose an unused name
  for the first row. The recursive invariant counts slots because contraction
  may give a later row two equal entries.
-/

namespace PolyHex.Matching

variable {E : Type} {n : Nat}

/-- Three occurrences of the same name force two equal positions. -/
def AtMostTwo {X : Type} (name : X → E) : Prop :=
  ∀ x y z, name x = name y → name x = name z → x = y ∨ x = z ∨ y = z

/-- The edges seen at three incidences cannot agree on three distinct faces. -/
def AtMostTwoFaces (edge : Fin n → Fin 4 → E) : Prop :=
  ∀ f g h i j k, edge f i = edge g j → edge f i = edge h k →
    f = g ∨ f = h ∨ g = h

/-- Each edge occurs on precisely two distinct faces. -/
def ExactlyTwoFaces (edge : Fin n → Fin 4 → E) : Prop :=
  ∀ e, ∃ f g, f ≠ g ∧ ∀ h, (∃ i, edge h i = e) ↔ (h = f ∨ h = g)

private theorem collision {X : Type} {P Q : X → Prop}
    (hp : ∀ x y, P x → P y → x = y) (hq : ∀ x y, Q x → Q y → x = y)
    {x y z : X} (hx : P x ∨ Q x) (hy : P y ∨ Q y) (hz : P z ∨ Q z) :
    x = y ∨ x = z ∨ y = z := by
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact Or.inl (hp x y hx hy)
    · rcases hz with hz | hz
      · exact Or.inr (Or.inl (hp x z hx hz))
      · exact Or.inr (Or.inr (hq y z hy hz))
  · rcases hy with hy | hy
    · rcases hz with hz | hz
      · exact Or.inr (Or.inr (hp y z hy hz))
      · exact Or.inr (Or.inl (hq x z hx hz))
    · exact Or.inl (hq x y hx hy)

theorem exactly_two_implies_bound (edge : Fin n → Fin 4 → E)
    (h : ExactlyTwoFaces edge) : AtMostTwoFaces edge := by
  intro f g i x y z hfg hfi
  obtain ⟨a, b, _, incident⟩ := h (edge f x)
  exact collision (P := fun v => v = a) (Q := fun v => v = b)
    (fun _ _ u v => u.trans v.symm) (fun _ _ u v => u.trans v.symm)
    ((incident f).mp ⟨x, rfl⟩) ((incident g).mp ⟨y, hfg.symm⟩)
    ((incident i).mp ⟨z, hfi.symm⟩)

abbrev Slot (n : Nat) := Fin n × Bool

private def zero (n : Nat) : Fin (n+1) := ⟨0, Nat.zero_lt_succ n⟩

@[elab_as_elim] private theorem splitIndex {n : Nat} {P : Fin (n+1) → Prop}
    (h0 : P (zero n)) (hs : ∀ i : Fin n, P i.succ) : ∀ i, P i
  | ⟨0, _⟩ => h0
  | ⟨k+1, h⟩ => hs ⟨k, Nat.lt_of_succ_lt_succ h⟩

private def headSlot (n : Nat) (b : Bool) : Slot (n+1) := (zero n, b)
private def liftSlot (x : Slot n) : Slot (n+1) := (x.1.succ, x.2)

private theorem separate (b : Bool) (x : Slot n) : headSlot n b ≠ liftSlot x := by
  intro h
  have hv : 0 = x.1.val.succ := congrArg (fun y : Slot (n+1) => y.1.val) h
  contradiction

private theorem lift_inj {x y : Slot n} (h : liftSlot x = liftSlot y) : x = y :=
  Prod.ext (Fin.succ_inj.mp (congrArg Prod.fst h))
    (congrArg (fun u : Slot (n+1) => u.2) h)

private theorem tail_unique (f : Slot (n+1) → E) (hf : AtMostTwo f) (b : Bool)
    (x y : Slot n) (hx : f (liftSlot x) = f (headSlot n b))
    (hy : f (liftSlot y) = f (headSlot n b)) : x = y := by
  have h := hf (headSlot n b) (liftSlot x) (liftSlot y) hx.symm hy.symm
  exact lift_inj ((h.resolve_left (separate b x)).resolve_left (separate b y))

variable [DecidableEq E]

private def merge (a b e : E) := if e = a then b else e

private theorem merged {a b e : E} (h : merge a b e = b) : e = a ∨ e = b := by
  by_cases he : e = a
  · exact Or.inl he
  · unfold merge at h
    rw [if_neg he] at h
    exact Or.inr h

private theorem unchanged {a b e : E} (h : merge a b e ≠ b) : e = merge a b e := by
  unfold merge at *
  by_cases he : e = a
  · exact False.elim (h (if_pos he))
  · exact (if_neg he).symm

/-- Drop row zero, replacing its first name by its second everywhere else. -/
def contract (f : Slot (n+1) → E) (x : Slot n) : E :=
  merge (f (headSlot n false)) (f (headSlot n true)) (f (liftSlot x))

theorem contract_preserves_bound (f : Slot (n+1) → E) (hf : AtMostTwo f) :
    AtMostTwo (contract f) := by
  intro x y z hxy hxz
  let a := f (headSlot n false)
  let b := f (headSlot n true)
  by_cases hit : contract f x = b
  · exact collision (P := fun u => f (liftSlot u) = a) (Q := fun u => f (liftSlot u) = b)
      (tail_unique f hf false) (tail_unique f hf true)
      (merged hit) (merged (hxy.symm.trans hit)) (merged (hxz.symm.trans hit))
  · have eq (u : Slot n) (hu : contract f x = contract f u) :
        f (liftSlot x) = f (liftSlot u) := by
      have hnu : contract f u ≠ b := fun h => hit (hu.trans h)
      exact (unchanged hit).trans (hu.trans (unchanged hnu).symm)
    rcases hf _ _ _ (eq y hxy) (eq z hxz) with h | h | h
    · exact Or.inl (lift_inj h)
    · exact Or.inr (Or.inl (lift_inj h))
    · exact Or.inr (Or.inr (lift_inj h))

/- An executable scan decides which of the two names to use on the way back. -/
private def seen : {k : Nat} → (Fin k → E) → E → Bool
  | 0, _, _ => false
  | k+1, f, e =>
    if f (zero k) = e then true else seen (fun i : Fin k => f i.succ) e

private theorem seen_spec : ∀ {k : Nat} (f : Fin k → E) (e : E),
    seen f e = true ↔ ∃ i, f i = e := by
  intro k
  induction k with
  | zero =>
    intro f e
    constructor
    · intro h
      change false = true at h
      contradiction
    · rintro ⟨i, _⟩
      exact Fin.elim0 i
  | succ k ih =>
    intro f e
    rw [seen]
    by_cases h : f (zero k) = e
    · rw [if_pos h]
      exact ⟨fun _ => ⟨zero k, h⟩, fun _ => rfl⟩
    · rw [if_neg h]
      constructor
      · intro hs
        obtain ⟨i, hi⟩ := (ih (fun i => f i.succ) e).mp hs
        exact ⟨i.succ, hi⟩
      · rintro ⟨i, hi⟩
        apply (ih (fun j => f j.succ) e).mpr
        revert hi
        refine splitIndex ?_ ?_ i
        · intro eq
          exact False.elim (h eq)
        · intro j eq
          exact ⟨j, eq⟩

def Valid (f : Slot n → E) (s : Fin n → Bool) : Prop :=
  ∀ i j, f (i, s i) = f (j, s j) → i = j

private def used (f : Slot (n+1) → E) (s : Fin n → Bool) (i : Fin n) :=
  f (liftSlot (i, s i))

/-- The two old names cannot both be selected in the tail. If they
    coincide, the original occurrence bound excludes even one tail hit. -/
theorem cannot_use_both (f : Slot (n+1) → E) (hf : AtMostTwo f)
    (s : Fin n → Bool) (hs : Valid (contract f) s)
    (i j : Fin n) (hi : used f s i = f (headSlot n false))
    (hj : used f s j = f (headSlot n true)) : False := by
  let a := f (headSlot n false)
  let b := f (headSlot n true)
  have hij : i = j := by
    apply hs
    change merge a b (used f s i) = merge a b (used f s j)
    change used f s i = a at hi
    change used f s j = b at hj
    rw [hi, hj]
    unfold merge
    rw [if_pos rfl]
    by_cases he : b = a
    · rw [if_pos he]
    · rw [if_neg he]
  have hab : a = b := hi.symm.trans ((congrArg (used f s) hij).trans hj)
  have h := hf (headSlot n false) (headSlot n true) (liftSlot (i, s i)) hab hi.symm
  rcases h with h | h | h
  · have bad : false = true := congrArg Prod.snd h
    contradiction
  · exact separate false _ h
  · exact separate true _ h

private def prepend (x : Bool) (s : Fin n → Bool) : Fin (n+1) → Bool
  | ⟨0, _⟩ => x
  | ⟨i+1, h⟩ => s ⟨i, Nat.lt_of_succ_lt_succ h⟩

def extend (f : Slot (n+1) → E) (s : Fin n → Bool) : Fin (n+1) → Bool :=
  prepend (seen (used f s) (f (headSlot n false))) s

theorem extend_valid (f : Slot (n+1) → E) (hf : AtMostTwo f)
    (s : Fin n → Bool) (hs : Valid (contract f) s) : Valid f (extend f s) := by
  let a := f (headSlot n false)
  have avoids (i : Fin n) : f (zero n, extend f s (zero n)) ≠ used f s i := by
    change f (headSlot n (seen (used f s) a)) ≠ used f s i
    cases hit : seen (used f s) a with
    | false =>
      intro eq
      have h := (seen_spec (used f s) a).mpr ⟨i, eq.symm⟩
      rw [hit] at h
      contradiction
    | true =>
      intro eq
      obtain ⟨j, hj⟩ := (seen_spec (used f s) a).mp hit
      exact cannot_use_both f hf s hs j i hj eq.symm
  intro i
  refine splitIndex ?_ ?_ i
  · intro j
    refine splitIndex ?_ ?_ j
    · exact fun _ => rfl
    · exact fun k h => False.elim (avoids k h)
  · intro k j
    refine splitIndex ?_ ?_ j
    · exact fun h => False.elim (avoids k h.symm)
    · intro l h
      apply congrArg Fin.succ
      apply hs
      exact congrArg (merge a (f (headSlot n true))) h

/-- Executable selection of one Boolean slot from each pair. -/
def choosePairs : {k : Nat} → (Slot k → E) → Fin k → Bool
  | 0, _ => fun i => Fin.elim0 i
  | _+1, f => extend f (choosePairs (contract f))

theorem choosePairs_valid : ∀ {k : Nat} (f : Slot k → E),
    AtMostTwo f → Valid f (choosePairs f) := by
  intro k
  induction k with
  | zero => intro f hf i; exact Fin.elim0 i
  | succ k ih =>
    intro f hf
    exact extend_valid f hf _ (ih (contract f) (contract_preserves_bound f hf))

/-- Retain slots zero and one of the four incidences of each quadrilateral. -/
def index : Bool → Fin 4
  | false => ⟨0, by decide⟩
  | true => ⟨1, by decide⟩

private theorem index_inj : ∀ i j, index i = index j → i = j := by decide

def pairNames (edge : Fin n → Fin 4 → E) (x : Slot n) : E :=
  edge x.1 (index x.2)

omit [DecidableEq E] in
theorem pair_bound (edge : Fin n → Fin 4 → E)
    (distinct : ∀ f i j, edge f i = edge f j → i = j)
    (bound : AtMostTwoFaces edge) : AtMostTwo (pairNames edge) := by
  have same (x y : Slot n) (he : pairNames edge x = pairNames edge y)
      (hf : x.1 = y.1) : x = y := by
    unfold pairNames at he
    rw [← hf] at he
    exact Prod.ext hf (index_inj _ _ (distinct _ _ _ he))
  intro x y z xy xz
  rcases bound x.1 y.1 z.1 _ _ _ xy xz with h | h | h
  · exact Or.inl (same x y xy h)
  · exact Or.inr (Or.inl (same x z xz h))
  · exact Or.inr (Or.inr (same y z (xy.symm.trans xz) h))

def chooseBase (edge : Fin n → Fin 4 → E) (f : Fin n) : Fin 4 :=
  index (choosePairs (pairNames edge) f)

theorem chooseBase_valid (edge : Fin n → Fin 4 → E)
    (distinct : ∀ f i j, edge f i = edge f j → i = j)
    (bound : AtMostTwoFaces edge) :
    ∀ f g, edge f (chooseBase edge f) = edge g (chooseBase edge g) → f = g :=
  choosePairs_valid (pairNames edge) (pair_bound edge distinct bound)

theorem distinct_base_edges (edge : Fin n → Fin 4 → E)
    (distinct : ∀ f i j, edge f i = edge f j → i = j)
    (bound : AtMostTwoFaces edge) :
    ∃ s : Fin n → Fin 4, ∀ f g, edge f (s f) = edge g (s g) → f = g :=
  ⟨chooseBase edge, chooseBase_valid edge distinct bound⟩

theorem quadrangulation_matching (edge : Fin n → Fin 4 → E)
    (distinct : ∀ f i j, edge f i = edge f j → i = j)
    (twice : ExactlyTwoFaces edge) :
    ∃ s : Fin n → Fin 4, ∀ f g, edge f (s f) = edge g (s g) → f = g :=
  distinct_base_edges edge distinct (exactly_two_implies_bound edge twice)

#print axioms exactly_two_implies_bound
#print axioms contract_preserves_bound
#print axioms cannot_use_both
#print axioms extend_valid
#print axioms choosePairs_valid
#print axioms pair_bound
#print axioms chooseBase_valid
#print axioms distinct_base_edges
#print axioms quadrangulation_matching

end PolyHex.Matching
