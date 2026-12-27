import TriangleSystem
import SingularData
import Mathlib.Tactic.Linarith

/-!
# Testing the boundary of a chain of straight triangles

The finite calculation works for arbitrary edge values. Geometric tests
are used only to identify the evaluations of the three parametrized sides.
No vanishing condition on a test around a triangle is assumed.
-/

namespace PolyHex.Singular

open PolyHex.Parity PolyHex.Boundary PolyHex.TriangleSystem
local infixl:65 " ⊕₂ " => addBit

variable {m n d q : Nat} {K : Set X}
variable {A₀ : Fin m → Fin n → Bool} {D : Fin m → Fin d → Bool}
variable {O : Fin m → Fin q → Bool}

theorem trace_evaluation (M : Fin m → Fin n → Bool) (rows : List (Fin m))
    (v : Fin n → Bool) :
    total rows (fun i => dot (M i) v) = dot (trace M rows) v := by
  induction rows with
  | nil => exact (dot_zero v).symm
  | cons i rows ih =>
    rw [total, ih]
    exact (dot_add (M i) (trace M rows) v).symm

theorem tested_tag (f : Edge n d q → Bool) (e : Edge n d q) :
    (dot (blockA e) (fun j => f (unknown j)) ⊕₂
      dot (blockD e) (fun j => f (diagonal j))) ⊕₂
      dot (blockO e) (fun j => f (original j)) = f e := by
  have zr : ∀ a : Bool, a ⊕₂ false = a := by decide
  rcases e with i | j | k
  · change (dot (point i) _ ⊕₂ dot (fun _ => false) _) ⊕₂ dot (fun _ => false) _ = _
    rw [dot_point, dot_zero, dot_zero, zr, zr]
    rfl
  · change (dot (fun _ => false) _ ⊕₂ dot (point j) _) ⊕₂ dot (fun _ => false) _ = _
    rw [dot_zero, dot_point, dot_zero, zr]
    rfl
  · change (dot (fun _ => false) _ ⊕₂ dot (fun _ => false) _) ⊕₂ dot (point k) _ = _
    rw [dot_zero, dot_zero, dot_point]
    rfl

/-- Split the evaluation on a triangle into the three blocks of the matrix. -/
theorem tested_row (G : Data K A₀ D O) (f : Edge n d q → Bool) (i : Fin m) :
    (G.row i).sum f =
      (dot (A₀ i) (fun j => f (unknown j)) ⊕₂ dot (D i) (fun j => f (diagonal j))) ⊕₂
      dot (O i) (fun j => f (original j)) := by
  rw [funext (G.incA i), funext (G.incD i), funext (G.incO i),
    dot_triangle, dot_triangle, dot_triangle, triangle_sum_add, triangle_sum_add]
  exact congrArg (G.row i).sum (funext (tested_tag f)).symm

/-- Any unknown and temporary diagonal terms which cancel geometrically
    contribute zero under every evaluation. -/
theorem tested_chain (G : Data K A₀ D O) (rows : List (Fin m))
    (cancelA : ∀ j, trace A₀ rows j = false) (cancelD : ∀ j, trace D rows j = false)
    (f : Edge n d q → Bool) :
    total rows (fun i => (G.row i).sum f) =
      dot (trace O rows) (fun j => f (original j)) := by
  rw [Necessity.total_congr rows _ _ (tested_row G f),
    Necessity.total_add, Necessity.total_add, trace_evaluation, trace_evaluation,
    trace_evaluation, funext cancelA, funext cancelD, dot_zero, dot_zero]
  rfl

noncomputable def affineTriangle (x y z : X) (p : X) : X :=
  p 0 • x + p 1 • y + p 2 • z

theorem continuous_affineTriangle (x y z : X) : Continuous (affineTriangle x y z) := by
  have coord (i : Fin 3) (a : X) : Continuous (fun p : X => p i • a) :=
    (continuous_apply i).smul continuous_const
  exact ((coord 0 x).add (coord 1 y)).add (coord 2 z)

theorem affineTriangle_mem {S : Set X} (h : Convex ℝ S) {x y z p : X}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    (nonnegative : ∀ i, 0 ≤ p i) (mass : p 0 + p 1 + p 2 = 1) :
    affineTriangle x y z p ∈ S := by
  have h₀ := nonnegative 0
  have h₁ := nonnegative 1
  have h₂ := nonnegative 2
  rcases (add_nonneg h₀ h₁).eq_or_lt with eq | pos
  · have a : p 0 = 0 := by linarith only [h₀, h₁, eq]
    have b : p 1 = 0 := by linarith only [h₀, h₁, eq]
    have c : p 2 = 1 := by linarith only [eq, mass]
    simpa only [affineTriangle, a, b, c, zero_smul, zero_add, one_smul] using hz
  · have normalized : p 0 / (p 0 + p 1) + p 1 / (p 0 + p 1) = 1 := by
      rw [← add_div, div_self (ne_of_gt pos)]
    have xy := h hx hy (div_nonneg h₀ pos.le) (div_nonneg h₁ pos.le) normalized
    have xyz := h xy hz pos.le h₂ mass
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ (ne_of_gt pos),
      mul_div_cancel₀ _ (ne_of_gt pos)] at xyz
    exact xyz

/- Each row defines a genuine continuous singular simplex, including its edges. -/

noncomputable def straightSimplex (G : Data K A₀ D O) (i : Fin m) : Simplex K :=
  let t := G.row i
  { map := affineTriangle t.x t.y t.z
    cont := (continuous_affineTriangle _ _ _).continuousOn
    into := fun _ hp => t.inside (affineTriangle_mem t.convex t.hx t.hy t.hz hp.1 hp.2) }

theorem affineTriangle_vertices (x y z : X) :
    affineTriangle x y z A = x ∧ affineTriangle x y z B = y ∧ affineTriangle x y z C = z := by
  change (1 : ℝ) • x + (0 : ℝ) • y + (0 : ℝ) • z = x ∧
    (0 : ℝ) • x + (1 : ℝ) • y + (0 : ℝ) • z = y ∧
    (0 : ℝ) • x + (0 : ℝ) • y + (1 : ℝ) • z = z
  simp only [one_smul, zero_smul, zero_add, add_zero, and_self]

theorem affineTriangle_side (x y z p q : X) :
    side (affineTriangle x y z) p q =
      line (affineTriangle x y z p) (affineTriangle x y z q) := by
  funext t j
  simp only [side, affineTriangle, line, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem line_test_symmetric {w : Path → Bool} (test : Test w) (x y : X) :
    w (line x y) = w (line y x) := by
  rw [← rev_line x y, test.reverse]

/-- All three paths agree as functions, so reversal is the only property
    of the test used here. Equality on the unit interval would suffice. -/
theorem straight_rim (G : Data K A₀ D O) (i : Fin m) {w : Path → Bool} (test : Test w) :
    rim w (straightSimplex G i) = (G.row i).sum (G.eval (fun x y => w (line x y))) := by
  let t := G.row i
  have vert := affineTriangle_vertices t.x t.y t.z
  rw [eval_on_triangle G _ (line_test_symmetric test)]
  change (w (side (affineTriangle t.x t.y t.z) A B) ⊕₂
          w (side (affineTriangle t.x t.y t.z) B C)) ⊕₂
          w (side (affineTriangle t.x t.y t.z) C A) = _
  rw [affineTriangle_side, affineTriangle_side, affineTriangle_side, vert.1, vert.2.1, vert.2.2]

theorem total_map {α β : Type} (xs : List α) (f : α → β) (g : β → Bool) :
    total (xs.map f) g = total xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons, total, ih, total]

/-- The witness list is fixed before the test is chosen. It is precisely
    the list of straight singular triangles for the selected rows. -/
theorem triangle_bounds (G : Data K A₀ D O) (rows : List (Fin m))
    (cancelA : ∀ j, trace A₀ rows j = false) (cancelD : ∀ j, trace D rows j = false) :
    Bounds K G.original (trace O rows) := by
  refine ⟨rows.map (straightSimplex G), ?_⟩
  intro w test
  rw [total_map, Necessity.total_congr rows _ _ (fun i => straight_rim G i test)]
  exact tested_chain G rows cancelA cancelD (G.eval (fun x y => w (line x y)))

theorem no_odd_of_even (G : Data K A₀ D O) (even : EvenBoundaries K G.original) :
    ¬ OddOriginalBoundary A₀ D O := by
  rintro ⟨rows, ha, hd, odd⟩
  have bound := even (trace O rows) (triangle_bounds G rows ha hd)
  rw [odd] at bound
  contradiction

theorem solution_of_even (G : Data K A₀ D O) (even : EvenBoundaries K G.original) :
    ∃ p : Fin n → Bool, (∀ i, dot (A₀ i) p = rhs O i) ∧
      ∀ i, (G.row i).sum (value p) = false :=
  of_no_odd G (no_odd_of_even G even)

theorem geometric_solution_of_even (G : Data K A₀ D O) (uniq : UniqueEdges G)
    (even : EvenBoundaries K G.original) :
    ∃ p : Fin n → Bool, ∃ ψ : X → X → Bool,
      (∀ i, dot (A₀ i) p = rhs O i) ∧ (∀ x y, ψ x y = ψ y x) ∧
      (∀ e x y, Joins (G.endpoints e) x y → ψ x y = value p e) ∧
      ∀ i, let t := G.row i
           (ψ t.x t.y ⊕₂ ψ t.y t.z) ⊕₂ ψ t.z t.x = false :=
  of_no_odd_geometric G uniq (no_odd_of_even G even)

#print axioms trace_evaluation
#print axioms tested_tag
#print axioms tested_row
#print axioms tested_chain
#print axioms continuous_affineTriangle
#print axioms affineTriangle_mem
#print axioms straightSimplex
#print axioms affineTriangle_vertices
#print axioms affineTriangle_side
#print axioms straight_rim
#print axioms triangle_bounds
#print axioms no_odd_of_even
#print axioms solution_of_even
#print axioms geometric_solution_of_even

end PolyHex.Singular
