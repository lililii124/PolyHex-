import Std

/-!
Pairing marked leaves in a finite, ordered rooted tree, as in Section 3.
A branch contains an actual tree edge. A fork combines two nonempty groups
of children at the *same* vertex. Thus an arbitrary arity is represented by
bracketing the children, with no synthetic graph edges.
-/

namespace PolyHex.Routing

inductive Shape : Bool → Type where
  | tip (marked : Bool) : Shape false
  | edge (child : Shape false) : Shape true
  | fork (left right : Shape true) : Shape true
  | node (children : Shape true) : Shape false

abbrev Tree := Shape false
abbrev Branches := Shape true

namespace Shape

/-- Consecutive preorder slots name the real edges and leaves. -/
def after : {k : Bool} → Shape k → Nat → Nat
  | _, .tip _, s => s+1
  | _, .edge t, s => t.after (s+1)
  | _, .fork l r, s => r.after (l.after s)
  | _, .node f, s => f.after s

def marked : {k : Bool} → Shape k → Nat
  | _, .tip m => if m then 1 else 0
  | _, .edge t => t.marked
  | _, .fork l r => l.marked + r.marked
  | _, .node f => f.marked

/-- The multiplicity of slot i in the tree, independently of routing.
    With edges=false only marked leaves are counted. -/
def slots (edges : Bool) : {k : Bool} → Shape k → Nat → Nat → Nat
  | _, .tip m, s, i => if edges then 0 else if m then (if i = s then 1 else 0) else 0
  | _, .edge t, s, i =>
    (if edges then (if i = s then 1 else 0) else 0) + slots edges t (s+1) i
  | _, .fork l r, s, i => slots edges l s i + slots edges r (l.after s) i
  | _, .node f, s, i => slots edges f s i

variable {k : Bool}

theorem after_mono (t : Shape k) (s : Nat) : s ≤ t.after s := by
  induction t generalizing s with
  | tip => exact Nat.le_succ s
  | edge _ ih => exact Nat.le_trans (Nat.le_succ s) (ih (s+1))
  | fork l _ ih jh => exact Nat.le_trans (ih s) (jh (l.after s))
  | node _ ih => exact ih s

private def Within (s e i v : Nat) : Prop :=
  v ≤ 1 ∧ (v ≠ 0 → s ≤ i ∧ i < e)

private theorem zeroWithin (s e i : Nat) : Within s e i 0 :=
  ⟨Nat.zero_le _, fun h => False.elim (h rfl)⟩

private theorem singleWithin (s i : Nat) :
    Within s (s+1) i (if i = s then 1 else 0) := by
  cases Nat.decEq i s with
  | isTrue h =>
    rw [if_pos h, h]
    exact ⟨Nat.le_refl _, fun _ => ⟨Nat.le_refl _, Nat.lt_succ_self _⟩⟩
  | isFalse h => rw [if_neg h]; exact zeroWithin _ _ _

private theorem adjacent {s m e i a b : Nat} (sm : s ≤ m) (me : m ≤ e)
    (ha : Within s m i a) (hb : Within m e i b) : Within s e i (a+b) := by
  cases Nat.lt_or_ge i m with
  | inl h =>
    have z : b = 0 := by
      cases Nat.decEq b 0 with
      | isTrue eq => exact eq
      | isFalse ne => exact False.elim (Nat.not_le_of_lt h (hb.2 ne).1)
    rw [z]
    exact ⟨ha.1, fun ne => ⟨(ha.2 ne).1, Nat.lt_of_lt_of_le (ha.2 ne).2 me⟩⟩
  | inr h =>
    have z : a = 0 := by
      cases Nat.decEq a 0 with
      | isTrue eq => exact eq
      | isFalse ne => exact False.elim (Nat.not_lt_of_ge h (ha.2 ne).2)
    rw [z, Nat.zero_add]
    exact ⟨hb.1, fun ne => ⟨Nat.le_trans sm (hb.2 ne).1, (hb.2 ne).2⟩⟩

private theorem bounded (t : Shape k) (edges : Bool) (s i : Nat) :
    Within s (t.after s) i (slots edges t s i) := by
  induction t generalizing s with
  | tip m =>
    cases edges with
    | true => exact zeroWithin _ _ _
    | false =>
      cases m with
      | false => exact zeroWithin _ _ _
      | true => exact singleWithin s i
  | edge t ih =>
    refine adjacent (Nat.le_succ s) (t.after_mono (s+1)) ?_ (ih (s+1))
    cases edges with
    | true => exact singleWithin s i
    | false => exact zeroWithin _ _ _
  | fork l r ih jh =>
    exact adjacent (l.after_mono s) (r.after_mono _) (ih s) (jh _)
  | node _ ih => exact ih s

theorem slots_unique (t : Shape k) (edges : Bool) (s i : Nat) :
    slots edges t s i ≤ 1 := (bounded t edges s i).1

end Shape

/-- An arm lists edges in order from its starting vertex to a terminal. -/
structure Arm where
  terminal : Nat
  spine : List Nat

def push (s : Nat) (a : Arm) : Arm := ⟨a.terminal, s :: a.spine⟩

/-- Two downward arms from distinct children of the same vertex.
    The path traverses the first arm backwards and the second forwards. -/
structure Path where
  left : Arm
  right : Arm

def Down : {k : Bool} → Shape k → Nat → Arm → Prop
  | _, .tip m, s, a => m = true ∧ a = ⟨s, []⟩
  | _, .edge t, s, a => ∃ b, Down t (s+1) b ∧ a = push s b
  | _, .fork l r, s, a => Down l s a ∨ Down r (l.after s) a
  | _, .node f, s, a => Down f s a

/-- A simple path between marked leaves either lies below the current root
    or joins arms coming through disjoint child groups at their common root. -/
def Valid : {k : Bool} → Shape k → Nat → Path → Prop
  | _, .tip _, _, _ => False
  | _, .edge t, s, p => Valid t (s+1) p
  | _, .fork l r, s, p => Valid l s p ∨ Valid r (l.after s) p ∨
      (Down l s p.left ∧ Down r (l.after s) p.right)
  | _, .node f, s, p => Valid f s p

structure Plan where
  done : List Path
  pending : Option Arm

def merge (x y : Plan) : Plan :=
  match x.pending with
  | none => ⟨x.done ++ y.done, y.pending⟩
  | some a =>
    match y.pending with
    | none => ⟨x.done ++ y.done, some a⟩
    | some b => ⟨⟨a,b⟩ :: (x.done ++ y.done), none⟩

def extend (s : Nat) (x : Plan) : Plan :=
  ⟨x.done, x.pending.map (push s)⟩

/-- Pair the pending arms whenever two become available. -/
def route : {k : Bool} → Shape k → Nat → Plan
  | _, .tip m, s => ⟨[], if m then some ⟨s, []⟩ else none⟩
  | _, .edge t, s => extend s (route t (s+1))
  | _, .fork l r, s => merge (route l s) (route r (l.after s))
  | _, .node f, s => route f s

#print axioms Shape.slots_unique

variable {k : Bool}

/-- Every finished pair is a path, and any pending arm reaches a marked leaf. -/
def Fits (t : Shape k) (s : Nat) (x : Plan) : Prop :=
  (∀ p ∈ x.done, Valid t s p) ∧ (∀ a, x.pending = some a → Down t s a)

private theorem all_append {ps qs : List Path} {P : Path → Prop}
    (hp : ∀ p ∈ ps, P p) (hq : ∀ p ∈ qs, P p) : ∀ p ∈ ps ++ qs, P p := by
  induction ps with
  | nil => exact hq
  | cons v vs ih =>
    intro p hm
    change p ∈ v :: (vs ++ qs) at hm
    cases hm with
    | head => exact hp v (.head _)
    | tail _ h => exact ih (fun a ha => hp a (.tail v ha)) p h

private theorem mergeFits {l r : Branches} {s : Nat} {x y : Plan}
    (hl : Fits l s x) (hr : Fits r (l.after s) y) :
    Fits (.fork l r) s (merge x y) := by
  rcases x with ⟨ps,u⟩
  rcases y with ⟨qs,v⟩
  have both : ∀ p ∈ ps ++ qs, Valid (.fork l r) s p :=
    all_append (ps := ps) (qs := qs)
      (fun p h => Or.inl (hl.1 p h)) (fun p h => Or.inr (Or.inl (hr.1 p h)))
  cases u with
  | none => exact ⟨both, fun a eq => Or.inr (hr.2 a eq)⟩
  | some a =>
    cases v with
    | none => exact ⟨both, fun b eq => Or.inl (hl.2 b eq)⟩
    | some b =>
      constructor
      · intro p hp
        change p ∈ (⟨a,b⟩ : Path) :: (ps ++ qs) at hp
        cases hp with
        | head => exact Or.inr (Or.inr ⟨hl.2 a rfl, hr.2 b rfl⟩)
        | tail _ h => exact both p h
      · intro c eq
        change none = some c at eq
        cases eq

private theorem extendFits {t : Tree} {s : Nat} {x : Plan}
    (h : Fits t (s+1) x) : Fits (.edge t) s (extend s x) := by
  rcases x with ⟨ps,o⟩
  refine ⟨h.1, ?_⟩
  intro b hb
  cases o with
  | none =>
    change none = some b at hb
    cases hb
  | some a =>
    change some (push s a) = some b at hb
    exact ⟨a, h.2 a rfl, (Option.some.inj hb).symm⟩

theorem route_valid (t : Shape k) (s : Nat) : Fits t s (route t s) := by
  induction t generalizing s with
  | tip m =>
    constructor
    · intro p hp
      change p ∈ ([] : List Path) at hp
      cases hp
    · intro a eq
      cases m with
      | false =>
        change none = some a at eq
        cases eq
      | true =>
        change some (⟨s, []⟩ : Arm) = some a at eq
        exact ⟨rfl, (Option.some.inj eq).symm⟩
  | edge _ ih => exact extendFits (ih (s+1))
  | fork l _ ih jh => exact mergeFits (ih s) (jh (l.after s))
  | node _ ih => exact ih s

/-- Sum a charge on the arms of each path, counting multiplicity. -/
def total (f : Arm → Nat) : List Path → Nat
  | [] => 0
  | p :: ps => (f p.left + f p.right) + total f ps

def charge (f : Arm → Nat) : Option Arm → Nat
  | none => 0
  | some a => f a

def cost (f : Arm → Nat) (x : Plan) : Nat :=
  charge f x.pending + total f x.done

private theorem total_append (f : Arm → Nat) (ps qs : List Path) :
    total f (ps ++ qs) = total f ps + total f qs := by
  induction ps with
  | nil => exact (Nat.zero_add _).symm
  | cons p ps ih =>
    change (f p.left + f p.right) + total f (ps ++ qs) =
      ((f p.left + f p.right) + total f ps) + total f qs
    rw [ih, Nat.add_assoc (f p.left + f p.right)]

theorem merge_cost (f : Arm → Nat) (x y : Plan) :
    cost f (merge x y) = cost f x + cost f y := by
  rcases x with ⟨ps,u⟩
  rcases y with ⟨qs,v⟩
  change _ = (charge f u + total f ps) + (charge f v + total f qs)
  rw [Nat.add_add_add_comm, ← total_append]
  cases u with
  | none =>
    change charge f v + total f (ps ++ qs) = (0 + charge f v) + _
    rw [Nat.zero_add]
  | some a =>
    cases v with
    | none => rfl
    | some b =>
      change 0 + ((f a + f b) + total f (ps ++ qs)) = (f a + f b) + _
      rw [Nat.zero_add]

private theorem extend_cost (s : Nat) (f : Arm → Nat) (x : Plan)
    (h : ∀ a, f (push s a) = f a) : cost f (extend s x) = cost f x := by
  rcases x with ⟨ps, _ | a⟩
  · rfl
  · change f (push s a) + total f ps = f a + total f ps
    rw [h]

def ends (i : Nat) (a : Arm) : Nat := if i = a.terminal then 1 else 0

def occurrences (i : Nat) : List Nat → Nat
  | [] => 0
  | e :: es => (if i = e then 1 else 0) + occurrences i es

def uses (i : Nat) (a : Arm) : Nat := occurrences i a.spine

theorem route_covers (t : Shape k) (s i : Nat) :
    cost (ends i) (route t s) = Shape.slots false t s i := by
  induction t generalizing s with
  | tip m => cases m <;> rfl
  | edge t ih =>
    change cost _ (extend s (route t (s+1))) = 0 + Shape.slots false t (s+1) i
    rw [extend_cost s (ends i) _ (fun _ => rfl), ih, Nat.zero_add]
  | fork l r ih jh =>
    change cost _ (merge (route l s) (route r (l.after s))) = _
    rw [merge_cost, ih, jh]
    rfl
  | node _ ih => exact ih s

private theorem edge_cost (x : Plan) (s i : Nat) :
    cost (uses i) (extend s x) ≤ (if i = s then 1 else 0) + cost (uses i) x := by
  rcases x with ⟨ps, _ | a⟩
  · exact Nat.le_add_left _ _
  · change ((if i = s then 1 else 0) + uses i a) + total (uses i) ps ≤
      _ + (uses i a + total (uses i) ps)
    rw [Nat.add_assoc]
    exact Nat.le_refl _

theorem route_consumes (t : Shape k) (s i : Nat) :
    cost (uses i) (route t s) ≤ Shape.slots true t s i := by
  induction t generalizing s with
  | tip m => cases m <;> exact Nat.le_refl 0
  | edge t ih =>
    exact Nat.le_trans (edge_cost (route t (s+1)) s i)
      (Nat.add_le_add_left (ih (s+1)) _)
  | fork l r ih jh =>
    change cost _ (merge (route l s) (route r (l.after s))) ≤ _
    rw [merge_cost]
    exact Nat.add_le_add (ih s) (jh _)
  | node _ ih => exact ih s

theorem route_balance (t : Shape k) (s : Nat) :
    cost (fun _ => 1) (route t s) = t.marked := by
  induction t generalizing s with
  | tip m => cases m <;> rfl
  | edge t ih =>
    change cost _ (extend s (route t (s+1))) = t.marked
    rw [extend_cost s (fun _ => 1) _ (fun _ => rfl), ih]
  | fork l r ih jh =>
    change cost _ (merge (route l s) (route r (l.after s))) = _
    rw [merge_cost, ih, jh]
    rfl
  | node _ ih => exact ih s

#print axioms route_valid
#print axioms merge_cost
#print axioms route_covers
#print axioms route_consumes
#print axioms route_balance

private theorem total_one (ps : List Path) :
    total (fun _ => 1) ps = ps.length + ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change (1+1) + total (fun _ => 1) ps = (ps.length+1)+(ps.length+1)
    rw [ih, Nat.add_add_add_comm, Nat.add_comm 1 ps.length]

private theorem twice_succ (n : Nat) : n.succ+n.succ = (n+n).succ.succ := by
  rw [Nat.succ_add]
  rfl

private theorem even_not_odd (m n : Nat) : m+m ≠ (n+n).succ := by
  induction m generalizing n with
  | zero => intro h; cases h
  | succ m ih =>
    cases n with
    | zero => rw [twice_succ]; intro h; cases Nat.succ.inj h
    | succ n =>
      rw [twice_succ, twice_succ]
      intro h
      exact ih n (Nat.succ.inj (Nat.succ.inj h))

private theorem twice_inj (m n : Nat) (h : m+m = n+n) : m=n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => cases h
  | succ m ih =>
    cases n with
    | zero => cases h
    | succ n =>
      rw [twice_succ, twice_succ] at h
      exact congrArg Nat.succ (ih n (Nat.succ.inj (Nat.succ.inj h)))

/-- Read a path in traversal order, reversing the first spine onto the second. -/
def reverseOnto : List Nat → List Nat → List Nat
  | [], ys => ys
  | x :: xs, ys => reverseOnto xs (x :: ys)

def Path.edges (p : Path) := reverseOnto p.left.spine p.right.spine

private theorem reverse_count (i : Nat) (xs ys : List Nat) :
    occurrences i (reverseOnto xs ys) = occurrences i xs + occurrences i ys := by
  induction xs generalizing ys with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih =>
    change occurrences i (reverseOnto xs (x :: ys)) =
      ((if i = x then 1 else 0) + occurrences i xs) + occurrences i ys
    rw [ih]
    change occurrences i xs + ((if i = x then 1 else 0) + occurrences i ys) = _
    rw [Nat.add_left_comm, Nat.add_assoc]

/-- Total number of traversals of edge i, including repeats within one path. -/
def traversals (i : Nat) : List Path → Nat
  | [] => 0
  | p :: ps => occurrences i p.edges + traversals i ps

theorem traversals_total (i : Nat) (ps : List Path) :
    traversals i ps = total (uses i) ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change occurrences i (reverseOnto p.left.spine p.right.spine) + traversals i ps =
      (uses i p.left + uses i p.right) + total (uses i) ps
    rw [reverse_count, ih]
    rfl

/-- Only marked leaves are endpoints, each exactly once. Each real edge
    is used at most once over the full list, and no other edge occurs. -/
structure Pairing (t : Tree) (n : Nat) (ps : List Path) : Prop where
  size : ps.length = n
  valid : ∀ p ∈ ps, Valid t 0 p
  covers : ∀ i, total (ends i) ps = Shape.slots false t 0 i
  unique : ∀ i, total (ends i) ps ≤ 1
  supported : ∀ i, traversals i ps ≤ Shape.slots true t 0 i
  disjoint : ∀ i, traversals i ps ≤ 1

/-- Constructive even-leaf routing. For any bracketing of any finite
    rooted tree, the computed plan is closed and pairs all marked leaves. -/
theorem route_even (t : Tree) (n : Nat) (h : t.marked = n + n) :
    (route t 0).pending = none ∧ Pairing t n (route t 0).done := by
  have bal := (route_balance t 0).trans h
  unfold cost at bal
  rw [total_one] at bal
  have closed : (route t 0).pending = none := by
    cases e : (route t 0).pending with
    | none => rfl
    | some a =>
      rw [e] at bal
      change 1 + ((route t 0).done.length + (route t 0).done.length) = n+n at bal
      rw [Nat.add_comm 1] at bal
      exact False.elim (even_not_odd n _ bal.symm)
  have drop (f : Arm → Nat) : cost f (route t 0) = total f (route t 0).done := by
    unfold cost
    rw [closed]
    exact Nat.zero_add _
  rw [closed] at bal
  change 0 + ((route t 0).done.length + (route t 0).done.length) = n+n at bal
  rw [Nat.zero_add] at bal
  have cover (i : Nat) : total (ends i) (route t 0).done = Shape.slots false t 0 i :=
    (drop (ends i)).symm.trans (route_covers t 0 i)
  have support (i : Nat) : traversals i (route t 0).done ≤ Shape.slots true t 0 i := by
    rw [traversals_total, ← drop]
    exact route_consumes t 0 i
  refine ⟨closed, twice_inj _ _ bal, (route_valid t 0).1, cover, ?_, support, ?_⟩
  · intro i
    rw [cover]
    exact t.slots_unique false 0 i
  · exact fun i => Nat.le_trans (support i) (t.slots_unique true 0 i)

#print axioms traversals_total
#print axioms route_even

/- At a retained degree-four vertex, identify the four children of the
   centroid subdivision by their outer faces. Order the ports so that A,B
   and C,D are the desired pairs. At a nonroot take D to be the parent. -/
inductive Port where
  | A | B | C | D

def Port.mate : Port → Port
  | .A => .B
  | .B => .A
  | .C => .D
  | .D => .C

/-- Each child is selected once with a different child, symmetrically. -/
theorem split_ports (p : Port) : p.mate.mate = p ∧ p.mate ≠ p := by
  cases p <;> exact ⟨rfl, by intro h; cases h⟩

/-- Four retained child edges at the root. The two new paths have no
    residual arm and the lists already completed below are preserved. -/
theorem split_four (a : Port → Arm) (ps qs rs ss : List Path) :
    merge (merge ⟨ps,some (a .A)⟩ ⟨qs,some (a .B)⟩)
          (merge ⟨rs,some (a .C)⟩ ⟨ss,some (a .D)⟩) =
      ⟨⟨a .A, a Port.A.mate⟩ :: ((ps ++ qs) ++ (⟨a .C, a Port.C.mate⟩ :: (rs ++ ss))),
        none⟩ := rfl

/-- With the fourth retained edge leading to the parent, the C arm alone
    goes up that edge. The A,B path is completed locally. -/
theorem split_three_up (a b c : Arm) (s : Nat) (ps qs rs : List Path) :
    extend s (merge (merge ⟨ps,some a⟩ ⟨qs,some b⟩) ⟨rs,some c⟩) =
      ⟨⟨a,b⟩ :: ((ps ++ qs) ++ rs), some (push s c)⟩ := rfl

#print axioms split_ports
#print axioms split_four
#print axioms split_three_up

end PolyHex.Routing
