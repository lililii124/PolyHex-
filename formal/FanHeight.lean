import PlanarRays
import PlanarSides

/-!
# Heights on a planar point set

We use the lower faces of a lifted set. Each old boundary piece must have
a strict supporting function through the removed vertex at height zero.
-/
namespace PolyHex.Prescribed
open Cubical Set

def Lower (V : Set X) (h : X → ℝ) (t : Fin 3 → X) (f : X →ᵃ[ℝ] ℝ) : Prop :=
  AffineIndependent ℝ t ∧ range t ⊆ V ∧ (∀ x ∈ V, f x ≤ h x) ∧ ∀ i, f (t i) = h (t i)

def Generic (V : Set X) (h : X → ℝ) : Prop :=
  ∀ t f, Lower V h t f → ∀ x ∈ V, f x = h x → x ∈ range t

namespace PlanarFan
variable {I : Type} (P : PlanarFan I)

def tips : Set X := {x | ∃ i, x ∈ (P.B i).extremePoints ℝ}

def Guard (h : X → ℝ) : Prop :=
  ∀ i, (P.B i).Nonempty → ∃ f : X →ᵃ[ℝ] ℝ, f P.v = 0 ∧
    (∀ x ∈ P.tips, x ∈ P.B i → f x = h x) ∧ (∀ x ∈ P.tips, x ∉ P.B i → f x < h x)

theorem tips_sub : P.tips ⊆ P.R := by
  rintro x ⟨i,xi⟩
  rw [P.bases i] at xi
  exact (extremePoints_convexHull_subset xi).1

theorem tips_finite : P.tips.Finite := P.finite.subset P.tips_sub

theorem tips_in : P.tips ⊆ P.S := by
  rintro x ⟨i,xi⟩
  exact P.base_sub i xi.1

theorem tips_planar : P.tips ⊆ Tri P.frame := P.tips_in.trans P.planar

theorem tip_extreme (i) {x} (hx : x ∈ P.tips) (b : x ∈ P.B i) :
    x ∈ (P.B i).extremePoints ℝ := by
  obtain ⟨j,hj⟩ := hx
  apply (P.contact i j).extremePoints_subset_extremePoints
  exact inter_extremePoints_subset_extremePoints_of_subset inter_subset_right ⟨⟨b,hj.1⟩,hj⟩

theorem tips_inter (i) : P.tips ∩ P.B i = (P.B i).extremePoints ℝ :=
  Subset.antisymm (fun _ h => P.tip_extreme i h.1 h.2) (fun _ h => ⟨⟨i,h⟩,h.1⟩)

#print axioms tips_sub
#print axioms tips_finite
#print axioms tips_in
#print axioms tips_planar
#print axioms tip_extreme
#print axioms tips_inter

end PlanarFan
end PolyHex.Prescribed
