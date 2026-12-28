import Mathlib.Analysis.Convex.Extreme
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Basic.Real.Basic

/-!
Three cross-version checks. The right sides record the two-ended
extremality predicates of Mathlib 4.14 and the standard path-space criterion.
-/
open Set
variable {A B : Set (Fin 3 → ℝ)} {x : Fin 3 → ℝ}

example : IsExtreme ℝ A B ↔
    B ⊆ A ∧ ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A → ∀ ⦃z⦄, z ∈ B →
      z ∈ openSegment ℝ u v → u ∈ B ∧ v ∈ B := by
  constructor
  · intro h
    exact ⟨h.subset, fun _ hu _ hv _ hz e =>
      ⟨h.left_mem_of_mem_openSegment hu hv hz e, h.right_mem_of_mem_openSegment hu hv hz e⟩⟩
  · rintro ⟨sub, pair⟩
    exact ⟨sub, fun _ hu _ hv _ hz e => (pair hu hv hz e).1⟩

example : x ∈ A.extremePoints ℝ ↔
    x ∈ A ∧ ∀ ⦃u⦄, u ∈ A → ∀ ⦃v⦄, v ∈ A →
      x ∈ openSegment ℝ u v → u = x ∧ v = x := by
  constructor
  · intro h
    exact ⟨h.1, fun u hu v hv e => (mem_extremePoints.mp h).2 u hu v hv e⟩
  · rintro ⟨hx, pair⟩
    exact ⟨hx, fun _ hu _ hv e => (pair hu hv e).1⟩

example {Y : Type*} [TopologicalSpace Y] :
    SimplyConnectedSpace Y ↔
      PathConnectedSpace Y ∧ ∀ a b : Y, Subsingleton (Path.Homotopic.Quotient a b) :=
  simply_connected_iff_paths_homotopic

#print axioms mem_extremePoints
#print axioms simply_connected_iff_paths_homotopic
