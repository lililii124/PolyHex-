import WeightedHalf
import QuadNet
import ConeGrid

/-!
# Weighted triangles as local quadrilateral nets

Under a positive projective map the three weight factors are multiplied
by the three respective denominators, up to one common positive scale.
The conclusion holds for every corner and every full closed face.
-/
namespace PolyHex.WeightedHalf
open Set Cubical Prescribed
open Projection (F D Hom)
noncomputable section

variable {v : Fin 3 → X} {w : Fin 3 → ℝ} (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)

def net : QuadNet (Tri v) (Fin 5) :=
  ⟨quad hv hw,cover hv hw,distinct hv hw,meet hv hw⟩

theorem net_rat (rv : ∀ i, RationalPoint (v i)) (rw : ∀ i, Rational.Scalar (w i)) :
    (net hv hw).Rational :=
  rational hv hw rv rw

theorem net_g (k) : (net hv hw).g k = quad hv hw k := rfl

end
section
variable {u v : Fin 3 → X} {a w : Fin 3 → ℝ} {M : Hom} {c : ℝ}
  (hu : AffineIndependent ℝ u) (ha : ∀ i, 0 < a i)
  (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)
  (hd : ∀ i, 0 < D M (u i)) (maps : ∀ i, F M (u i) = v i)
  (hc : 0 < c) (compat : ∀ i, a i * D M (u i) = c * w i)

include hd maps hc compat

theorem quad_map (k j) : F M ((quad hu ha k).v j) = (quad hv hw k).v j := by
  rw [corner,corner]
  exact point_map hd maps hw hc compat _

theorem body_map (k) : F M '' (quad hu ha k).body = (quad hv hw k).body := by
  have pos : Projection.PositiveOn M (range u) := by
    rintro _ ⟨i,rfl⟩
    exact hd i
  have hp : Projection.PositiveOn M (range (quad hu ha k).v) := fun _ h =>
    Projection.positive_convexHull pos (subset hu ha k (subset_convexHull ℝ _ h))
  have eq : F M ∘ (quad hu ha k).v = (quad hv hw k).v :=
    funext (quad_map hu ha hv hw hd maps hc compat k)
  rw [Quad.body, Projection.image_convexHull hp, ← range_comp, eq]
  rfl

theorem net_map (k) : F M '' ((net hu ha).g k).body = ((net hv hw).g k).body :=
  body_map hu ha hv hw hd maps hc compat k

end

theorem mid_map {u v : Fin 3 → X} {a w : Fin 3 → ℝ} {M : Hom} {c : ℝ}
    (hd : ∀ i, 0 < D M (u i)) (maps : ∀ i, F M (u i) = v i)
    (hw : ∀ i, 0 < w i) (hc : 0 < c) (compat : ∀ i, a i * D M (u i) = c * w i) :
    F M (mid u a) = mid v w := point_map hd maps hw hc compat 3

#print axioms net
#print axioms net_rat
#print axioms net_g
#print axioms quad_map
#print axioms body_map
#print axioms net_map
#print axioms mid_map

end PolyHex.WeightedHalf
