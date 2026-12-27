import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Necessity

/-!
# From real segments to the three blocks of a finite boundary matrix

Each indexed triangle is given by actual endpoints in three-space, up to
either orientation on each edge. A convex subset of K contains its vertices.
A half-face witness for a temporary diagonal records an unordered triple of
edge tags. All matrix identities used by diagonal elimination are derived below.
-/

namespace PolyHex.TriangleSystem

open PolyHex.Parity PolyHex.Boundary
local infixl:65 " ⊕₂ " => addBit

abbrev X := Fin 3 → ℝ
abbrev Edge (n d q : Nat) := Sum (Fin n) (Sum (Fin d) (Fin q))

variable {m n d q k : Nat} {K : Set X}
variable {A : Fin m → Fin n → Bool} {D : Fin m → Fin d → Bool}
variable {O : Fin m → Fin q → Bool}

def unknown (i : Fin n) : Edge n d q := .inl i
def diagonal (i : Fin d) : Edge n d q := .inr (.inl i)
def original (i : Fin q) : Edge n d q := .inr (.inr i)

def blockA : Edge n d q → Fin n → Bool
  | .inl i => point i
  | _ => fun _ => false

def blockD : Edge n d q → Fin d → Bool
  | .inr (.inl i) => point i
  | _ => fun _ => false

def blockO : Edge n d q → Fin q → Bool
  | .inr (.inr i) => point i
  | _ => fun _ => false

def value (p : Fin n → Bool) : Edge n d q → Bool
  | .inl i => p i
  | .inr (.inl _) => false
  | .inr (.inr _) => true

def Joins (ends : X × X) (x y : X) : Prop :=
  ends = (x, y) ∨ ends = (y, x)

structure Triangle (K : Set X) (ends : Edge n d q → X × X) where
  x : X
  y : X
  z : X
  xy : Edge n d q
  yz : Edge n d q
  zx : Edge n d q
  hxy : Joins (ends xy) x y
  hyz : Joins (ends yz) y z
  hzx : Joins (ends zx) z x
  carrier : Set X
  convex : Convex ℝ carrier
  inside : carrier ⊆ K
  hx : x ∈ carrier
  hy : y ∈ carrier
  hz : z ∈ carrier

variable {ends : Edge n d q → X × X}

def Triangle.sum (t : Triangle K ends) (f : Edge n d q → Bool) : Bool :=
  (f t.xy ⊕₂ f t.yz) ⊕₂ f t.zx

structure Data (K : Set X) (A : Fin m → Fin n → Bool) (D : Fin m → Fin d → Bool)
    (O : Fin m → Fin q → Bool) where
  endpoints : Edge n d q → X × X
  row : Fin m → Triangle K endpoints
  incA : ∀ i j, A i j = (row i).sum (fun e => blockA e j)
  incD : ∀ i j, D i j = (row i).sum (fun e => blockD e j)
  incO : ∀ i j, O i j = (row i).sum (fun e => blockO e j)
  half : Fin d → Fin m
  half_edges : ∀ j, ∃ a b : Fin q,
    let t := row (half j)
    [t.xy, t.yz, t.zx].Perm [diagonal j, original a, original b]

def Data.original (G : Data K A D O) (i : Fin q) : X × X :=
  G.endpoints (PolyHex.TriangleSystem.original i)

def Data.eval (G : Data K A D O) (φ : X → X → Bool) (e : Edge n d q) :=
  φ (G.endpoints e).1 (G.endpoints e).2

private theorem xor_swap : ∀ a b c : Bool,
    a ⊕₂ (b ⊕₂ c) = b ⊕₂ (a ⊕₂ c) := by decide

theorem total_permutation {α : Type} {xs ys : List α} (f : α → Bool)
    (perm : xs.Perm ys) : total xs f = total ys f := by
  induction perm with
  | nil => rfl
  | cons x _ ih => rw [total, total, ih]
  | swap x y l => exact xor_swap _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

private theorem total_three {α : Type} (f : α → Bool) (a b c : α) :
    total [a,b,c] f = (f a ⊕₂ f b) ⊕₂ f c := by
  change f a ⊕₂ (f b ⊕₂ (f c ⊕₂ false)) = _
  have hz : ∀ t : Bool, t ⊕₂ false = t := by decide
  rw [hz, Necessity.bit_assoc]

theorem half_sum (G : Data K A D O) (j : Fin d) :
    ∃ a b : Fin q, ∀ f : Edge n d q → Bool,
      (G.row (G.half j)).sum f = (f (diagonal j) ⊕₂ f (original a)) ⊕₂ f (original b) := by
  obtain ⟨a, b, perm⟩ := G.half_edges j
  refine ⟨a, b, fun f => ?_⟩
  have h := total_permutation f perm
  rw [total_three, total_three] at h
  exact h

theorem half_unknown (G : Data K A D O) (j : Fin d) (e : Fin n) :
    A (G.half j) e = false := by
  obtain ⟨a,b,h⟩ := half_sum G j
  rw [G.incA, h]
  rfl

theorem half_diagonal (G : Data K A D O) (j k : Fin d) :
    D (G.half j) k = point j k := by
  obtain ⟨a,b,h⟩ := half_sum G j
  rw [G.incD, h]
  change (point j k ⊕₂ false) ⊕₂ false = point j k
  cases point j k <;> rfl

theorem half_original (G : Data K A D O) (j : Fin d) :
    ∃ a b : Fin q, ∀ e, O (G.half j) e = point a e ⊕₂ point b e := by
  obtain ⟨a,b,h⟩ := half_sum G j
  refine ⟨a,b,fun e => ?_⟩
  rw [G.incO, h]
  rfl

theorem solvable_iff (G : Data K A D O) :
    Solvable A (rhs O) ↔ ¬ OddOriginalBoundary A D O :=
  solvable_iff_no_odd_original_boundary A D O G.half
    (half_unknown G) (half_diagonal G) (half_original G)

/- Evaluating an indexed row on endpoint values. -/

theorem dot_zero (p : Fin n → Bool) : dot (fun _ => false) p = false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change dot (fun _ => false) (fun j : Fin n => p j.succ) = false
    exact ih _

theorem dot_point (p : Fin n → Bool) (i : Fin n) : dot (point i) p = p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Necessity.index_cases ?_ ?_ i
    · change p (Necessity.first n) ⊕₂ dot (fun _ => false) (fun j : Fin n => p j.succ) = _
      rw [dot_zero]
      cases p (Necessity.first n) <;> rfl
    · intro j
      exact ih (fun k => p k.succ) j

private theorem xor_and : ∀ x y z : Bool,
    ((x ⊕₂ y) && z) = (x && z) ⊕₂ (y && z) := by decide

theorem dot_add (a b p : Fin n → Bool) :
    dot (fun i => a i ⊕₂ b i) p = dot a p ⊕₂ dot b p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [dot, xor_and, ih (fun j => a j.succ) (fun j => b j.succ) (fun j => p j.succ),
      Necessity.bit_interchange]
    rfl

theorem dot_triangle (t : Triangle K ends) (M : Edge n d q → Fin k → Bool)
    (p : Fin k → Bool) :
    dot (fun j => t.sum (fun e => M e j)) p = t.sum (fun e => dot (M e) p) := by
  unfold Triangle.sum
  rw [dot_add (fun j => M t.xy j ⊕₂ M t.yz j) (M t.zx), dot_add]

theorem triangle_sum_add (t : Triangle K ends) (f g : Edge n d q → Bool) :
    t.sum f ⊕₂ t.sum g = t.sum (fun e => f e ⊕₂ g e) := by
  unfold Triangle.sum
  rw [Necessity.bit_interchange, Necessity.bit_interchange (f t.xy)]

theorem eval_tag (p : Fin n → Bool) (e : Edge n d q) :
    dot (blockA e) p ⊕₂ dot (blockO e) (fun _ => true) = value p e := by
  rcases e with i | j | k
  · change dot (point i) p ⊕₂ dot (fun _ : Fin q => false) (fun _ => true) = p i
    rw [dot_point, dot_zero]
    cases p i <;> rfl
  · change dot (fun _ => false) p ⊕₂ dot (fun _ : Fin q => false) (fun _ => true) = false
    rw [dot_zero, dot_zero]
    rfl
  · change dot (fun _ => false) p ⊕₂ dot (point k) (fun _ => true) = true
    rw [dot_zero, dot_point]
    rfl

theorem row_value (G : Data K A D O) (p : Fin n → Bool) (i : Fin m) :
    dot (A i) p ⊕₂ rhs O i = (G.row i).sum (value p) := by
  unfold rhs
  rw [← Necessity.dot_ones, funext (G.incA i), funext (G.incO i),
      dot_triangle, dot_triangle, triangle_sum_add]
  exact congrArg (G.row i).sum (funext (eval_tag p))

theorem row_closed_iff (G : Data K A D O) (p : Fin n → Bool) (i : Fin m) :
    dot (A i) p = rhs O i ↔ (G.row i).sum (value p) = false := by
  have bit : ∀ x y : Bool, x = y ↔ x ⊕₂ y = false := by decide
  rw [← row_value]
  exact bit _ _

/- Transfer directly from a symmetric real-point cochain to the input system. -/

theorem eval_on_edge (G : Data K A D O) (φ : X → X → Bool)
    (symm : ∀ x y, φ x y = φ y x) {e : Edge n d q} {x y : X}
    (h : Joins (G.endpoints e) x y) : G.eval φ e = φ x y := by
  unfold Data.eval
  rcases h with forward | backward
  · rw [forward]
  · rw [backward]
    exact symm _ _

theorem eval_on_triangle (G : Data K A D O) (φ : X → X → Bool)
    (symm : ∀ x y, φ x y = φ y x) (i : Fin m) :
    let t := G.row i
    t.sum (G.eval φ) = (φ t.x t.y ⊕₂ φ t.y t.z) ⊕₂ φ t.z t.x := by
  let t := G.row i
  change t.sum (G.eval φ) = _
  unfold Triangle.sum
  rw [eval_on_edge G φ symm t.hxy, eval_on_edge G φ symm t.hyz,
      eval_on_edge G φ symm t.hzx]

theorem phi_diagonal (G : Data K A D O) (φ : X → X → Bool)
    (orig : ∀ i, φ (G.original i).1 (G.original i).2 = true)
    (cycles : ∀ i, (G.row i).sum (G.eval φ) = false) (j : Fin d) :
    G.eval φ (diagonal j) = false := by
  obtain ⟨a,b,h⟩ := half_sum G j
  have hz := cycles (G.half j)
  have ha : G.eval φ (original a) = true := orig a
  have hb : G.eval φ (original b) = true := orig b
  rw [h, ha, hb] at hz
  have clear : ∀ x : Bool, (x ⊕₂ true) ⊕₂ true = false → x = false := by decide
  exact clear _ hz

/-- The restriction to unknown edges itself solves the system. -/
theorem restricted_solution (G : Data K A D O) (φ : X → X → Bool)
    (symm : ∀ x y, φ x y = φ y x)
    (orig : ∀ i, φ (G.original i).1 (G.original i).2 = true)
    (closed : ∀ S : Set X, Convex ℝ S → S ⊆ K → ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      (φ x y ⊕₂ φ y z) ⊕₂ φ z x = false) :
    ∀ i, dot (A i) (fun k => G.eval φ (unknown k)) = rhs O i := by
  have cycles : ∀ i, (G.row i).sum (G.eval φ) = false := by
    intro i
    let t := G.row i
    rw [eval_on_triangle G φ symm i]
    exact closed t.carrier t.convex t.inside t.x t.hx t.y t.hy t.z t.hz
  have agree : G.eval φ = value (fun k => G.eval φ (unknown k)) := by
    funext e
    rcases e with i | j | k
    · rfl
    · exact phi_diagonal G φ orig cycles j
    · exact orig k
  intro i
  apply (row_closed_iff G _ i).mpr
  rw [← agree]
  exact cycles i

theorem of_phi (G : Data K A D O) (φ : X → X → Bool)
    (symm : ∀ x y, φ x y = φ y x)
    (orig : ∀ i, φ (G.original i).1 (G.original i).2 = true)
    (closed : ∀ S : Set X, Convex ℝ S → S ⊆ K → ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      (φ x y ⊕₂ φ y z) ⊕₂ φ z x = false) :
    Solvable A (rhs O) ∧ ¬ OddOriginalBoundary A D O := by
  have sol : Solvable A (rhs O) :=
    ⟨_, restricted_solution G φ symm orig closed⟩
  exact ⟨sol, (solvable_iff G).mp sol⟩

/-- For the converse, value extends p by zero on every diagonal and one on
    every original edge. The resulting value closes around each input triangle. -/
theorem of_no_odd (G : Data K A D O) (no : ¬ OddOriginalBoundary A D O) :
    ∃ p : Fin n → Bool, (∀ i, dot (A i) p = rhs O i) ∧
      ∀ i, (G.row i).sum (value p) = false := by
  obtain ⟨p,h⟩ := (solvable_iff G).mpr no
  exact ⟨p,h,fun i => (row_closed_iff G p i).mp (h i)⟩

/- With unique geometric edge indices, the result can also be read as an
   unoriented function of the actual endpoints. Its off-mesh values are zero.
   No assertion of closure on arbitrary triples of points is made here. -/

def UniqueEdges (G : Data K A D O) : Prop :=
  ∀ (e f : Edge n d q) (x y : X), Joins (G.endpoints e) x y →
    Joins (G.endpoints f) x y → e = f

noncomputable def realize (G : Data K A D O) (p : Fin n → Bool) (x y : X) : Bool := by
  classical
  exact decide (∃ e, Joins (G.endpoints e) x y ∧ value p e = true)

theorem realize_true (G : Data K A D O) (p : Fin n → Bool) (x y : X) :
    realize G p x y = true ↔ ∃ e, Joins (G.endpoints e) x y ∧ value p e = true := by
  classical
  unfold realize
  exact decide_eq_true_iff

private theorem bit_ext : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide

theorem realize_symm (G : Data K A D O) (p : Fin n → Bool) (x y : X) :
    realize G p x y = realize G p y x := by
  apply bit_ext
  rw [realize_true, realize_true]
  constructor
  · rintro ⟨e,join,hit⟩
    exact ⟨e,Or.symm join,hit⟩
  · rintro ⟨e,join,hit⟩
    exact ⟨e,Or.symm join,hit⟩

theorem realize_edge (G : Data K A D O) (uniq : UniqueEdges G) (p : Fin n → Bool)
    {x y : X} {e : Edge n d q} (inc : Joins (G.endpoints e) x y) :
    realize G p x y = value p e := by
  apply bit_ext
  rw [realize_true]
  constructor
  · rintro ⟨f,j,h⟩
    rw [uniq e f x y inc j]
    exact h
  · exact fun h => ⟨e,inc,h⟩

theorem of_no_odd_geometric (G : Data K A D O) (uniq : UniqueEdges G)
    (no : ¬ OddOriginalBoundary A D O) :
    ∃ p : Fin n → Bool, ∃ ψ : X → X → Bool,
      (∀ i, dot (A i) p = rhs O i) ∧ (∀ x y, ψ x y = ψ y x) ∧
      (∀ e x y, Joins (G.endpoints e) x y → ψ x y = value p e) ∧
      ∀ i, let t := G.row i
           (ψ t.x t.y ⊕₂ ψ t.y t.z) ⊕₂ ψ t.z t.x = false := by
  obtain ⟨p,hp,cycles⟩ := of_no_odd G no
  refine ⟨p,realize G p,hp,realize_symm G p,fun _ _ _ => realize_edge G uniq p,?_⟩
  intro i
  let t := G.row i
  change (realize G p t.x t.y ⊕₂ realize G p t.y t.z) ⊕₂ realize G p t.z t.x = false
  rw [realize_edge G uniq p t.hxy, realize_edge G uniq p t.hyz, realize_edge G uniq p t.hzx]
  exact cycles i

#print axioms half_sum
#print axioms solvable_iff
#print axioms row_value
#print axioms row_closed_iff
#print axioms eval_on_triangle
#print axioms phi_diagonal
#print axioms restricted_solution
#print axioms of_phi
#print axioms of_no_odd
#print axioms of_no_odd_geometric

end PolyHex.TriangleSystem
