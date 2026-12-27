import WeightedHalfChart

/-!
# The five weighted quadrilaterals and their boundary

The middle point of the median has a formula involving only its two
endpoints and their weights. The two remaining sides are whole edges.
-/
namespace PolyHex.WeightedHalf
open Set Cubical Prescribed Rational
open Projection (F D PositiveOn)
noncomputable section

variable {v : Fin 3 → X} {w : Fin 3 → ℝ} (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)

theorem quad_positive (k) :
    PositiveOn (chart hv hw).toLinearMap (HalfTemplate.quad k).body :=
  fun _ hx => positive hv hw (HalfTemplate.subset k hx)

def quad (k : Fin 5) : Quad :=
  Projection.mapQuad (HalfTemplate.quad k) (chart hv hw).injective (quad_positive hv hw k)

theorem quad_body (k) :
    (quad hv hw k).body = F (chart hv hw).toLinearMap '' (HalfTemplate.quad k).body :=
  Projection.mapQuad_body _ _ _

theorem corner (k j) :
    (quad hv hw k).v j = point v w (HalfTemplate.layout k j) := by
  rw [quad,Projection.mapQuad_v,HalfTemplate.corner,image_node]

theorem cover : (⋃ k, (quad hv hw k).body) = convexHull ℝ (range v) := by
  simp only [quad_body,← image_iUnion,HalfTemplate.cover,image_triangle]

theorem coverage (x : X) : x ∈ convexHull ℝ (range v) ↔ ∃ k, x ∈ (quad hv hw k).body := by
  rw [← cover hv hw,mem_iUnion]

theorem subset (k) : (quad hv hw k).body ⊆ convexHull ℝ (range v) :=
  fun _ h => (coverage hv hw _).mpr ⟨_,h⟩

theorem meet (k l) :
    IsExtreme ℝ (quad hv hw k).body ((quad hv hw k).body ∩ (quad hv hw l).body) := by
  rw [quad_body,quad_body,← (injective hv hw).image_inter
    (HalfTemplate.subset k) (HalfTemplate.subset l)]
  exact (Projection.image_isExtreme_iff (quad_positive hv hw k)
    ((injective hv hw).mono (HalfTemplate.subset k)) (HalfTemplate.quad k).convex
    inter_subset_left).mpr (HalfTemplate.meet k l)

theorem distinct : Function.Injective (fun k => (quad hv hw k).body) := by
  intro k l e
  simp only [quad_body] at e
  exact HalfTemplate.distinct (((injective hv hw).image_eq_image_iff
    (HalfTemplate.subset k) (HalfTemplate.subset l)).mp e)

theorem rational (rv : ∀ i, RationalPoint (v i)) (rw : ∀ i, Scalar (w i)) (k j) :
    RationalPoint ((quad hv hw k).v j) := by
  rw [corner]
  exact point_rational hw rv rw _

theorem outer_order :
    (quad hv hw 1).v 0 = v 0 ∧ (quad hv hw 1).v 1 = v 1 ∧
    (quad hv hw 2).v 0 = v 1 ∧ (quad hv hw 2).v 1 = v 2 ∧
    (quad hv hw 3).v 0 = v 2 ∧ (quad hv hw 3).v 1 = mid v w ∧
    (quad hv hw 4).v 0 = mid v w ∧ (quad hv hw 4).v 1 = v 0 := by
  have h := (realizes hv hw).vertices
  have d := image_d hv hw
  exact ⟨h 0,h 1,h 1,h 2,h 2,d,d,h 0⟩

theorem edge_si : ∃ k, IsExtreme ℝ (quad hv hw k).body (segment ℝ (v 0) (v 1)) := by
  obtain ⟨a,b,_⟩ := outer_order hv hw
  rw [← a,← b]
  exact ⟨1,(quad hv hw 1).sides 0⟩

theorem edge_im : ∃ k, IsExtreme ℝ (quad hv hw k).body (segment ℝ (v 1) (v 2)) := by
  obtain ⟨_,_,a,b,_⟩ := outer_order hv hw
  rw [← a,← b]
  exact ⟨2,(quad hv hw 2).sides 0⟩

theorem edge_sd : ∃ k, IsExtreme ℝ (quad hv hw k).body (segment ℝ (v 0) (mid v w)) := by
  obtain ⟨_,_,_,_,_,_,a,b⟩ := outer_order hv hw
  rw [segment_symm,← a,← b]
  exact ⟨4,(quad hv hw 4).sides 0⟩

theorem edge_dm : ∃ k, IsExtreme ℝ (quad hv hw k).body (segment ℝ (mid v w) (v 2)) := by
  obtain ⟨_,_,_,_,a,b,_⟩ := outer_order hv hw
  rw [segment_symm,← a,← b]
  exact ⟨3,(quad hv hw 3).sides 0⟩

#print axioms quad_positive
#print axioms quad_body
#print axioms corner
#print axioms cover
#print axioms coverage
#print axioms subset
#print axioms meet
#print axioms distinct
#print axioms rational
#print axioms outer_order
#print axioms edge_si
#print axioms edge_im
#print axioms edge_sd
#print axioms edge_dm
end
end PolyHex.WeightedHalf
