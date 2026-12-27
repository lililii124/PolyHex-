import Std

/-!
# The cell bound for general topology

We count a construction recorded by a Run. Its initial data give actual
walks in the dual graph and the multiset of tetrahedral face incidences.
Its refinement trees record the loss of original vertices on each split.
The local data describe the four table shapes of Appendix A and the
completion choices of Sections 7 and 8. Geometry is outside this module.
-/

namespace PolyHex.CellCount

abbrev Edge := Nat × Nat

/-- The two orientations of an interior adjacency may both be used. -/
inductive Walk (es : List Edge) : Nat → Nat → Prop where
  | refl (x) : Walk es x x
  | step {x y} : (x,y) ∈ es → Walk es x y
  | symm {x y} : Walk es x y → Walk es y x
  | trans {x y z} : Walk es x y → Walk es y z → Walk es x z

def Connected (vs : List Nat) (es : List Edge) : Prop :=
  ∀ x ∈ vs, ∀ y ∈ vs, Walk es x y

private theorem walk_empty {x y} (h : Walk [] x y) : x = y := by
  induction h with
  | refl => rfl
  | step h => cases h
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private def collapse (a b x : Nat) := if x = b then a else x

private def shrink (a b : Nat) (e : Edge) : Edge :=
  (collapse a b e.1, collapse a b e.2)

private theorem mem_map {es : List Edge} {e : Edge} (h : e ∈ es) (f : Edge → Edge) :
    f e ∈ es.map f := by
  induction h with
  | head => exact .head _
  | tail x _ ih => exact .tail (f x) ih

private theorem map_len (es : List Edge) (f : Edge → Edge) :
    (es.map f).length = es.length := by
  induction es with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

/-- Contract the first edge, renaming the vertex b to a everywhere. -/
private theorem contract {es : List Edge} {a b x y}
    (h : Walk ((a,b)::es) x y) :
    Walk (es.map (shrink a b)) (collapse a b x) (collapse a b y) := by
  induction h with
  | refl => exact .refl _
  | step h =>
    cases h with
    | head =>
      have left : collapse a b a = a := by
        unfold collapse
        cases Nat.decEq a b with
        | isTrue eq => rw [if_pos eq]
        | isFalse ne => rw [if_neg ne]
      have right : collapse a b b = a := if_pos rfl
      rw [left,right]
      exact .refl _
    | tail _ h => exact .step (mem_map h (shrink a b))
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

/-- Removing b from a list of distinct vertices loses at most one vertex. -/
private theorem drop_vertex (b : Nat) (vs : List Nat) (h : vs.Nodup) :
    ∃ ws : List Nat, ws.Nodup ∧ (∀ x ∈ ws, x ∈ vs ∧ x ≠ b) ∧
      vs.length ≤ ws.length + 1 := by
  induction vs with
  | nil => exact ⟨[], .nil, (fun _ hx => by cases hx), Nat.zero_le _⟩
  | cons v vs ih =>
    cases h with
    | cons ne tail =>
      cases Nat.decEq v b with
      | isTrue eq =>
        subst b
        exact ⟨vs, tail, fun x hx => ⟨.tail v hx, fun h => ne x hx h.symm⟩, Nat.le_refl _⟩
      | isFalse distinct =>
        obtain ⟨ws, nd, keep, size⟩ := ih tail
        refine ⟨v::ws, .cons (fun x hx => ne x (keep x hx).1) nd, ?_, Nat.succ_le_succ size⟩
        intro x hx
        cases hx with
        | head => exact ⟨.head _, distinct⟩
        | tail _ hx => exact ⟨.tail _ (keep x hx).1, (keep x hx).2⟩

private theorem connected_aux (n : Nat) (vs : List Nat) (es : List Edge)
    (size : es.length = n) (nd : vs.Nodup) (conn : Connected vs es) :
    vs.length ≤ n+1 := by
  induction n generalizing vs es with
  | zero =>
    cases es with
    | cons => cases size
    | nil =>
      cases vs with
      | nil => exact Nat.zero_le _
      | cons v vs =>
        cases vs with
        | nil => exact Nat.le_refl _
        | cons w ws =>
          cases nd with
          | cons ne _ =>
            exact False.elim (ne w (.head _) (walk_empty
              (conn v (.head _) w (.tail v (.head _)))))
  | succ n ih =>
    cases es with
    | nil => cases size
    | cons e es =>
      obtain ⟨a,b⟩ := e
      obtain ⟨ws, nd', keep, len⟩ := drop_vertex b vs nd
      have conn' : Connected ws (es.map (shrink a b)) := by
        intro x hx y hy
        obtain ⟨hx', xn⟩ := keep x hx
        obtain ⟨hy', yn⟩ := keep y hy
        have path := contract (conn x hx' y hy')
        unfold collapse at path
        rw [if_neg xn, if_neg yn] at path
        exact path
      have eq := (map_len es (shrink a b)).trans (Nat.succ.inj size)
      exact Nat.le_trans len (Nat.succ_le_succ (ih ws _ eq nd' conn'))

theorem connected_bound (vs : List Nat) (es : List Edge) (nd : vs.Nodup)
    (conn : Connected vs es) : vs.length ≤ es.length + 1 :=
  connected_aux es.length vs es rfl nd conn

#print axioms connected_bound

/-- Entries of inner are owners of the two sides of each interior triangle.
    Entries of outer are owners of the two boundary triangles of each quad.
    The latter need not be different owners. -/
def owners : List Edge → List Nat
  | [] => []
  | (a,b) :: es => a :: b :: owners es

def slots : List Nat → List Nat
  | [] => []
  | v :: vs => v :: v :: v :: v :: slots vs

structure Source where
  ids : List Nat
  inner : List Edge
  outer : List Edge
  distinct : ids.Nodup
  connected : Connected ids inner
  incidences : (owners (inner ++ outer)).Perm (slots ids)

def Source.T (s : Source) := s.ids.length
def Source.F (s : Source) := s.outer.length

private theorem perm_len {α : Type} {xs ys : List α} (h : xs.Perm ys) :
    xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih
  | swap => rfl
  | trans _ _ ih jh => exact ih.trans jh

private theorem append_len {α : Type} (xs ys : List α) :
    (xs ++ ys).length = xs.length + ys.length := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons _ xs ih =>
    change (xs ++ ys).length.succ = xs.length.succ + ys.length
    rw [ih,Nat.succ_add]

private theorem owner_count (es : List Edge) : (owners es).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a,b⟩ := e
    change (owners es).length + 2 = 2 * es.length.succ
    rw [ih, Nat.mul_succ]

private theorem slot_count (vs : List Nat) : (slots vs).length = 4 * vs.length := by
  induction vs with
  | nil => rfl
  | cons _ vs ih =>
    change (slots vs).length + 4 = 4 * vs.length.succ
    rw [ih, Nat.mul_succ]

theorem Source.incidence_count (s : Source) : 2 * (s.inner.length + s.F) = 4 * s.T := by
  have h := perm_len s.incidences
  rw [owner_count, slot_count, append_len] at h
  exact h

private theorem double_le {a b : Nat} (h : 2*a ≤ 2*b) : a ≤ b := by
  cases Nat.lt_or_ge b a with
  | inr le => exact le
  | inl lt =>
    rw [Nat.two_mul, Nat.two_mul] at h
    exact False.elim (Nat.not_lt_of_ge h (Nat.add_lt_add lt lt))

private theorem cancel_le {a b c : Nat} (h : a+b ≤ a+c) : b ≤ c := by
  cases Nat.lt_or_ge c b with
  | inr le => exact le
  | inl lt => exact False.elim (Nat.not_lt_of_ge h (Nat.add_lt_add_left lt a))

theorem Source.total_faces (s : Source) : s.inner.length + s.F = s.T + s.T := by
  have four : 4*s.T = 2*(s.T + s.T) := by
    rw [Nat.succ_mul 3, Nat.succ_mul 2, Nat.add_assoc, Nat.mul_add, Nat.two_mul s.T]
  have h := s.incidence_count.trans four
  exact Nat.le_antisymm (double_le (Nat.le_of_eq h)) (double_le (Nat.le_of_eq h.symm))

theorem Source.boundary_bound (s : Source) : s.F ≤ s.T + 1 := by
  have conn : s.T ≤ s.inner.length + 1 :=
    connected_bound s.ids s.inner s.distinct s.connected
  have slots := Nat.le_of_eq s.total_faces
  have h := Nat.add_le_add_right conn s.F
  rw [Nat.add_right_comm] at h
  have bound := Nat.le_trans h (Nat.succ_le_succ slots)
  exact cancel_le (a := s.T) bound

#print axioms Source.incidence_count
#print axioms Source.boundary_bound

/-- k counts original vertices still present. A branch used by a pyramid
    may terminate without leaving any tetrahedral descendant. -/
inductive Cut (α : Type) : Nat → Type where
  | discarded {k} : Cut α k
  | survivor {k} (a : α) : Cut α k
  | bisect {k i j} (endpoints : 2 ≤ k) (lossL : i < k) (lossR : j < k)
      (left : Cut α i) (right : Cut α j) : Cut α k

namespace Cut

variable {α : Type} {k : Nat}

def depth : {k : Nat} → Cut α k → Nat
  | _, .discarded => 0
  | _, .survivor _ => 0
  | _, .bisect _ _ _ l r => (max l.depth r.depth) + 1

def survivors : {k : Nat} → Cut α k → List α
  | _, .discarded => []
  | _, .survivor a => [a]
  | _, .bisect _ _ _ l r => l.survivors ++ r.survivors

private theorem max_le {a b n : Nat} : max a b ≤ n ↔ a ≤ n ∧ b ≤ n := by
  rw [Nat.max_def]
  cases Nat.decLe a b with
  | isTrue h =>
    rw [if_pos h]
    exact ⟨fun hb => ⟨Nat.le_trans h hb, hb⟩, fun p => p.2⟩
  | isFalse h =>
    rw [if_neg h]
    exact ⟨fun ha => ⟨ha, Nat.le_trans (Nat.le_of_not_le h) ha⟩, fun p => p.1⟩

/-- A split requires two original vertices. Both subtrees lose at least
    one such vertex, regardless of the intervening operations elsewhere. -/
theorem depth_limit (d : Cut α k) (n : Nat) (h : k ≤ n+1) : d.depth ≤ n := by
  induction d generalizing n with
  | discarded | survivor => exact Nat.zero_le _
  | bisect two left right l r ih jh =>
    cases n with
    | zero =>
      have impossible := Nat.le_of_succ_le_succ (Nat.le_trans two h)
      exact False.elim (Nat.not_succ_le_zero _ impossible)
    | succ n =>
      have hl := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le left h)
      have hr := Nat.le_of_lt_succ (Nat.lt_of_lt_of_le right h)
      exact Nat.succ_le_succ (max_le.mpr ⟨ih n hl, jh n hr⟩)

private theorem pow_pos (n : Nat) : 1 ≤ 2^n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem width (d : Cut α k) (n : Nat) (h : d.depth ≤ n) :
    d.survivors.length ≤ 2^n := by
  induction d generalizing n with
  | discarded => exact Nat.zero_le _
  | survivor => exact pow_pos _
  | bisect _ _ _ l r ih jh =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ n =>
      have sides : l.depth ≤ n ∧ r.depth ≤ n :=
        max_le.mp (Nat.le_of_succ_le_succ h)
      change (l.survivors ++ r.survivors).length ≤ 2^n.succ
      rw [append_len, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add (ih n sides.1) (jh n sides.2)

theorem depth_bound (d : Cut α 4) : d.depth ≤ 3 := d.depth_limit 3 (Nat.le_refl _)
theorem leaf_bound (d : Cut α 4) : d.survivors.length ≤ 8 := d.width 3 d.depth_bound

end Cut

#print axioms Cut.depth_limit
#print axioms Cut.width
#print axioms Cut.depth_bound
#print axioms Cut.leaf_bound

private def bill {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + bill f xs

private theorem bill_le {α : Type} (f : α → Nat) (xs : List α)
    (n : Nat) (h : ∀ x, f x ≤ n) : bill f xs ≤ n * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change f x + bill f xs ≤ n * xs.length.succ
    rw [Nat.mul_succ, Nat.add_comm (n * xs.length)]
    exact Nat.add_le_add (h x) ih

private def collect {α β : Type} (f : α → List β) : List α → List β
  | [] => []
  | x :: xs => f x ++ collect f xs

private theorem collect_le {α β : Type} (f : α → List β) (xs : List α)
    (n : Nat) (h : ∀ x, (f x).length ≤ n) :
    (collect f xs).length ≤ n * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    change (f x ++ collect f xs).length ≤ n * xs.length.succ
    rw [append_len, Nat.mul_succ, Nat.add_comm (n * xs.length)]
    exact Nat.add_le_add (h x) ih

/-- Reflection contributes two copies per surface quad and one additional
    cell per edge of the section. A mixed triangle has two five-quad halves. -/
def reflected (quads trace : Nat) := 2 * quads + trace

def mixed := 2 * 5
def frustum := reflected (16 * mixed + 2) (4 * 2)
def terminal := reflected (4 * mixed) (2 + 2 * 2)

theorem local_counts : frustum = 332 ∧ terminal = 86 := ⟨rfl, rfl⟩

/-- The exchange case, the 3+1 fan, the 4+0 subdivision into three fans,
    and the unrestricted 2+2 subdivision into two terminals and two fans. -/
inductive Residual where
  | exchange
  | threeOne
  | fourZero
  | fallback

def Residual.pieces : Residual → Nat
  | .exchange => 1
  | .threeOne => 3
  | .fourZero => 3 * 3
  | .fallback => 2 + 3 + 3

def Residual.cells (r : Residual) := terminal * r.pieces

theorem Residual.piece_bound (r : Residual) : r.pieces ≤ 9 := by
  cases r <;> decide

theorem Residual.cost_bound (r : Residual) : r.cells ≤ 774 :=
  Nat.mul_le_mul_left terminal r.piece_bound

/-- Each actual table row has a recorded completion. Only the lengths of
    the four reference tables enter the bound, not their coordinates. -/
structure Table (n : Nat) where
  rows : List Residual
  count : rows.length = n

def Table.cells {n} (r : Table n) := bill Residual.cells r.rows

theorem Table.cost_bound {n} (r : Table n) (limit : Nat) (h : n ≤ limit) :
    r.cells ≤ 774 * limit := by
  have cost := bill_le _ r.rows _ Residual.cost_bound
  rw [r.count] at cost
  exact Nat.le_trans cost (Nat.mul_le_mul_left 774 h)

/-- An ordinary tetrahedron incurs just one local completion. A passage
    adds one frustum and has the T0 or T1 list. -/
inductive Parent where
  | ordinary (r : Residual)
  | t0 (r : Table 25)
  | t1 (r : Table 26)

def Parent.cells : Parent → Nat
  | .ordinary r => r.cells
  | .t0 r => frustum + r.cells
  | .t1 r => frustum + r.cells

theorem Parent.cost_bound (p : Parent) : p.cells ≤ 20456 := by
  cases p with
  | ordinary r => exact Nat.le_trans r.cost_bound (by decide)
  | t0 r => exact Nat.add_le_add_left (r.cost_bound 26 (by decide)) frustum
  | t1 r => exact Nat.add_le_add_left (r.cost_bound 26 (Nat.le_refl _)) frustum

/-- A pyramid has four frusta and uses P0 or P1. -/
inductive Pyramid where
  | p0 (r : Table 102)
  | p1 (r : Table 81)

def Pyramid.cells : Pyramid → Nat
  | .p0 r => 4 * frustum + r.cells
  | .p1 r => 4 * frustum + r.cells

theorem Pyramid.cost_bound (p : Pyramid) : p.cells ≤ 80276 := by
  cases p with
  | p0 r => exact Nat.add_le_add_left (r.cost_bound 102 (Nat.le_refl _)) (4 * frustum)
  | p1 r => exact Nat.add_le_add_left (r.cost_bound 102 (by decide)) (4 * frustum)

/-- Resolve a retained degree-four vertex by coning all four outer faces.
    Any other surviving tetrahedron contributes exactly one parent. -/
inductive Resolution where
  | intact (p : Parent)
  | degreeFour (a b c d : Parent)

def Resolution.parents : Resolution → List Parent
  | .intact p => [p]
  | .degreeFour a b c d => [a,b,c,d]

theorem Resolution.parent_bound (r : Resolution) : r.parents.length ≤ 4 := by
  cases r with
  | intact => exact (by decide : 1 ≤ 4)
  | degreeFour => exact Nat.le_refl _

def Resolution.split : Resolution → Nat
  | .intact _ => 0
  | .degreeFour _ _ _ _ => 1

private theorem resolution_count (rs : List Resolution) :
    (collect Resolution.parents rs).length = rs.length + 3 * bill Resolution.split rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have contribution : r.parents.length = 1 + 3 * r.split := by cases r <;> rfl
    change (r.parents ++ collect Resolution.parents rs).length =
      rs.length.succ + 3 * (r.split + bill Resolution.split rs)
    rw [append_len, contribution, ih, Nat.add_add_add_comm, Nat.add_comm 1 rs.length,
      Nat.mul_add]

#print axioms local_counts
#print axioms Residual.cost_bound
#print axioms Table.cost_bound
#print axioms Parent.cost_bound
#print axioms Pyramid.cost_bound
#print axioms Resolution.parent_bound

/-- One cut tree per input tetrahedron. The trees carry the records of
    all surviving tetrahedra. There is one pyramid record per prescribed
    quadrilateral, regardless of how many cut branches were discarded. -/
structure Run where
  source : Source
  roots : List (Cut Resolution 4)
  rootCount : roots.length = source.T
  pyramids : List Pyramid
  pyramidCount : pyramids.length = source.F

namespace Run

variable (r : Run)

def T := r.source.T
def F := r.source.F
def survivors := collect Cut.survivors r.roots
def degreeFour := bill Resolution.split r.survivors
def parents := collect Resolution.parents r.survivors
def H := bill Parent.cells r.parents + bill Pyramid.cells r.pyramids

theorem boundary_bound : r.F ≤ r.T + 1 := r.source.boundary_bound

theorem survivor_bound : r.survivors.length ≤ 8 * r.T := by
  have h := collect_le _ r.roots 8 Cut.leaf_bound
  rw [r.rootCount] at h
  exact h

theorem degree_four_count :
    r.parents.length = r.survivors.length + 3 * r.degreeFour :=
  resolution_count r.survivors

theorem refinement_bound : r.parents.length ≤ 4 * r.survivors.length :=
  collect_le _ _ _ Resolution.parent_bound

private theorem regroup (a b n : Nat) : a * (b * n) = a * b * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ b, Nat.mul_add, ih, Nat.mul_succ (a*b)]

private theorem distribute (a b n : Nat) : (a+b) * n = a*n + b*n := by
  rw [Nat.mul_comm (a+b), Nat.mul_add, Nat.mul_comm n a, Nat.mul_comm n b]

theorem parent_bound : r.parents.length ≤ 32 * r.T := by
  have h := Nat.le_trans r.refinement_bound (Nat.mul_le_mul_left 4 r.survivor_bound)
  rw [regroup] at h
  exact h

theorem local_budget :
    r.H ≤ 20456 * r.parents.length + 80276 * r.F := by
  have p := bill_le _ r.pyramids _ Pyramid.cost_bound
  rw [r.pyramidCount] at p
  exact Nat.add_le_add (bill_le _ _ _ Parent.cost_bound) p

/-- Appendix A, with the T0, T1, P0 and P1 table sizes. -/
theorem explicit_bound : r.H ≤ 734868 * r.T + 80276 := by
  have h := Nat.le_trans r.local_budget (Nat.add_le_add
    (Nat.mul_le_mul_left 20456 r.parent_bound)
    (Nat.mul_le_mul_left 80276 r.boundary_bound))
  rw [regroup, Nat.mul_succ 80276, ← Nat.add_assoc, ← distribute] at h
  exact h

/-- Using F ≤ 2T directly gives a homogeneous estimate even for T = 0. -/
theorem linear_bound : r.H ≤ 815144 * r.T := by
  have boundary : r.F ≤ 2 * r.T := by
    change r.source.F ≤ 2 * r.source.T
    rw [Nat.two_mul, ← r.source.total_faces]
    exact Nat.le_add_left _ _
  have h := Nat.le_trans r.local_budget (Nat.add_le_add
    (Nat.mul_le_mul_left 20456 r.parent_bound)
    (Nat.mul_le_mul_left 80276 boundary))
  rw [regroup, regroup, ← distribute] at h
  exact h

end Run

#print axioms Run.survivor_bound
#print axioms Run.degree_four_count
#print axioms Run.refinement_bound
#print axioms Run.parent_bound
#print axioms Run.local_budget
#print axioms Run.explicit_bound
#print axioms Run.linear_bound


/-- One block of output cells per recorded parent, in the same order.
    Each block is charged only against the completion choices of that parent. -/
inductive Blocks {α β : Type} (cost : α → Nat) : List α → List β → Prop where
  | nil : Blocks cost [] []
  | cons {p ps} {block rest : List β}
      (fits : block.length ≤ cost p) (tail : Blocks cost ps rest) :
      Blocks cost (p::ps) (block ++ rest)

private theorem block_bound {α β : Type} {cost : α → Nat} {ps : List α} {xs : List β}
    (h : Blocks cost ps xs) : xs.length ≤ bill cost ps := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons fits _ ih =>
    rw [append_len]
    exact Nat.add_le_add fits ih

/-- Output may be globally reordered. The permutation preserves the
    multiplicity of every cell in the recorded local blocks. -/
def Run.Output {β : Type} (r : Run) (cells : List β) : Prop :=
  ∃ ts ps, cells.Perm (ts ++ ps) ∧
    Blocks Parent.cells r.parents ts ∧ Blocks Pyramid.cells r.pyramids ps

theorem Run.Output.cost {β : Type} {r : Run} {cells : List β}
    (h : r.Output cells) : cells.length ≤ r.H := by
  obtain ⟨ts,ps,perm,ht,hp⟩ := h
  rw [perm_len perm, append_len]
  exact Nat.add_le_add (block_bound ht) (block_bound hp)

theorem Run.Output.bounds {β : Type} {r : Run} {cells : List β}
    (h : r.Output cells) :
    cells.length ≤ 734868 * r.T + 80276 ∧ cells.length ≤ 815144 * r.T :=
  ⟨Nat.le_trans h.cost r.explicit_bound, Nat.le_trans h.cost r.linear_bound⟩

#print axioms Run.Output.cost
#print axioms Run.Output.bounds

end PolyHex.CellCount
