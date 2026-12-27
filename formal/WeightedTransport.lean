import WeightedTriangle
import FillingMap

/-!
# Naturality of the entire mixed triangle under positive projective maps

The weight at the split point is the mean of the endpoint weights.
Multiplying it by the denominator at the split point gives the mean
of the transported weights, even for a non-affine map.
-/
namespace PolyHex.WeightedTriangle
open Set Cubical Prescribed
open Projection (F D Hom)
variable {u v : Triple} {a w : Weights} {M : Hom} {c : ℝ}
  (hu : AffineIndependent ℝ u) (ha : ∀ i, 0 < a i)
  (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)
  (hd : ∀ i, 0 < D M (u i)) (maps : ∀ i, F M (u i) = v i)
  (hc : 0 < c) (compat : ∀ i, a i * D M (u i) = c * w i)

include hd ha in
theorem position_positive (b i) : 0 < D M (part u a b i) := by
  fin_cases i
  · exact hd 0
  · exact hd (tip b)
  · have pos : Projection.PositiveOn M (range u) := by
      rintro _ ⟨j,rfl⟩
      exact hd j
    have sub := (subset_iUnion (fun d => Tri (part u a d)) b).trans (part_cover ha u).subset
    exact Projection.positive_convexHull pos
      (sub (subset_convexHull ℝ _ (mem_range_self (2 : Fin 3))))

include ha hd maps hc compat in
theorem position_map (b i) : F M (part u a b i) = part v w b i := by
  fin_cases i
  · exact maps 0
  · exact maps (tip b)
  · change F M (cut _ _ _ _) = cut _ _ _ _
    rw [cut_map (hd 1) (hd 2) (ha 1) (ha 2) hc (compat 1) (compat 2),maps,maps]

include ha compat in
theorem weights_map (b i) :
    weights a b i * D M (part u a b i) = c * weights w b i := by
  fin_cases i
  · exact compat 0
  · exact compat (tip b)
  · change (a 1+a 2)/2 * D M (cut (u 1) (u 2) (a 1) (a 2)) = c * ((w 1+w 2)/2)
    rw [div_mul_eq_mul_div,cut_denominator _ _ _ (ha 1) (ha 2),compat,compat,
      ← mul_add,mul_div_assoc]

include hd maps hc compat

theorem vertex_map (k j) :
    F M (((net hu ha).g k).v j) = ((net hv hw).g k).v j :=
  WeightedHalf.quad_map _ _ _ _ (position_positive ha hd k.1)
    (position_map ha hd maps hc compat k.1) hc (weights_map ha compat k.1) k.2 j

theorem net_map (k) :
    F M '' ((net hu ha).g k).body = ((net hv hw).g k).body :=
  WeightedHalf.net_map _ _ _ _ (position_positive ha hd k.1)
    (position_map ha hd maps hc compat k.1) hc (weights_map ha compat k.1) k.2

theorem carry_image {K : Set X} {I : Type} (L : HexFilling K I)
    (h : ∀ k, L.HasFacet (F M '' ((net hu ha).g k).body))
    (iv : AffineIndependent ℝ v) (pos : ∀ i, 0 < w i) : Carried L v w := by
  refine ⟨iv,pos,fun k => ?_⟩
  rw [← net_map hu ha iv pos hd maps hc compat]
  exact h k

#print axioms position_positive
#print axioms position_map
#print axioms weights_map
#print axioms vertex_map
#print axioms net_map
#print axioms carry_image
end PolyHex.WeightedTriangle
