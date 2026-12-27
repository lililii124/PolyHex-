import CubeQuads
import PyramidFaces

/-!
# Certifying cubical geometry by strict supporting planes

Each of six rows specifies equality at the four corners of one
coordinate face and a strict inequality at all four other corners.
The numbering of the faces agrees with the unit cube example.
-/
namespace PolyHex.HexSupport
open Set Cubical CubeExample

def On (f : Fin 6) (u : Corner) : Prop := coords u (axis f) = high f

instance (f : Fin 6) (u : Corner) : Decidable (On f u) := by unfold On; infer_instance

structure Planes (p : Corner → X) where
  cut : Fin 6 → (X →ₗ[ℝ] ℝ)
  rhs : Fin 6 → ℝ
  eq : ∀ f u, On f u → cut f (p u) = rhs f
  pos : ∀ f u, ¬ On f u → rhs f < cut f (p u)

def index (u : Corner) : Fin 4 :=
  if u.2.1 then (if u.1 then 2 else 3) else (if u.1 then 1 else 0)

def stack (a b : Fin 4 → X) (u : Corner) := (if u.2.2 then b else a) (index u)

def body (p : Corner → X) := convexHull ℝ (range p)

def sideBody (p : Corner → X) (f : Fin 6) :=
  convexHull ℝ (range (p ∘ cycle f))

theorem stack_base (a b : Fin 4 → X) :
    sideBody (stack a b) 4 = convexHull ℝ (range a) := by
  have eq : stack a b ∘ cycle 4 = a := by funext i; fin_cases i <;> rfl
  rw [sideBody,eq]

theorem stack_top (a b : Fin 4 → X) :
    sideBody (stack a b) 5 = convexHull ℝ (range b) := by
  have eq : stack a b ∘ cycle 5 = b := by funext i; fin_cases i <;> rfl
  rw [sideBody,eq]

theorem stack_body (a b : Fin 4 → X) :
    body (stack a b) = convexHull ℝ (convexHull ℝ (range a) ∪ convexHull ℝ (range b)) := by
  have eq : range (stack a b) = range a ∪ range b := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩
      unfold stack
      split
      · exact Or.inr (mem_range_self _)
      · exact Or.inl (mem_range_self _)
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨cycle 4 i,by fin_cases i <;> rfl⟩
      · exact ⟨cycle 5 i,by fin_cases i <;> rfl⟩
  rw [body,eq]
  refine Subset.antisymm (convexHull_mono (union_subset_union
    (subset_convexHull _ _) (subset_convexHull _ _))) ?_
  exact convexHull_min (union_subset (convexHull_mono subset_union_left)
    (convexHull_mono subset_union_right)) (convex_convexHull _ _)

#print axioms Planes
#print axioms stack
#print axioms stack_base
#print axioms stack_top
#print axioms stack_body
end PolyHex.HexSupport
