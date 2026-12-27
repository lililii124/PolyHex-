import WeightedHalfNodes
import TrianglePlanes
import ProjectFaces

/-!
# Positive projective charts on a weighted triangle

A rational fourth point extends each triangular frame. Only the first
three prescribed point images and their homogeneous factors affect the
result on the triangle.
-/
namespace PolyHex.WeightedHalf
open Set Cubical Prescribed Rational
open HalfTemplate (base node triangle)
open Projection (F D PositiveOn H)
noncomputable section

variable {v : Fin 3 → X} {w : Fin 3 → ℝ} (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)

def complete : Fin 4 → X := Fin.cons (Classical.choose (TrianglePlanes.fourth v hv)) v

theorem complete_indep : AffineIndependent ℝ (complete hv) :=
  (Classical.choose_spec (TrianglePlanes.fourth v hv)).2

theorem complete_succ (i : Fin 3) : complete hv i.succ = v i :=
  Fin.cons_succ _ _ _

theorem complete_rational (rv : ∀ i, RationalPoint (v i)) (j : Fin 4) :
    RationalPoint (complete hv j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (Classical.choose_spec (TrianglePlanes.fourth v hv)).1
  · rw [complete_succ]
    exact rv i

def extend (w : Fin 3 → ℝ) : Fin 4 → ℝ := Fin.cons 1 w

theorem extend_succ (w : Fin 3 → ℝ) (i : Fin 3) : extend w i.succ = w i :=
  Fin.cons_succ _ _ _

include hw in
theorem extend_positive (j) : 0 < extend w j := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact zero_lt_one
  · rw [extend_succ]
    exact hw i

theorem extend_rational (rw : ∀ i, Scalar (w i)) : Coords (extend w) := by
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact Scalar.one
  · rw [extend_succ]
    exact rw i

def chart : H ≃ₗ[ℝ] H :=
  Frame.tetraMap _ _ (complete_indep HalfTemplate.independent) (complete_indep hv)
    (extend w) (extend_positive hw)

theorem realizes : Frame.Realizes (chart hv hw).toLinearMap base v w := by
  refine Frame.realizes_of_equiv _ _ _ _ hw ?_
  intro i
  have hi := (Frame.tetrahedron _ _ (complete_indep HalfTemplate.independent)
    (complete_indep hv) _ (extend_positive hw)).homogeneous i.succ
  rw [complete_succ,complete_succ,extend_succ] at hi
  exact hi

theorem chart_rational (rv : ∀ i, RationalPoint (v i)) (rw : ∀ i, Scalar (w i)) :
    RationalMap (chart hv hw).toLinearMap ∧ RationalMap (chart hv hw).symm.toLinearMap := by
  have rb : ∀ i, RationalPoint (base i) := by
    intro i
    fin_cases i <;> intro j <;> fin_cases j <;>
      first | exact Scalar.zero | exact (show Scalar 10 from ⟨10,by norm_num⟩)
  exact Rational.tetrahedron (complete_indep HalfTemplate.independent) (complete_indep hv)
    (complete_rational HalfTemplate.independent rb) (complete_rational hv rv)
    (extend_rational rw) (extend_positive hw)

theorem base_positive (i) : 0 < D (chart hv hw).toLinearMap (base i) := by
  rw [(realizes hv hw).denominators]
  exact hw i

theorem positive : PositiveOn (chart hv hw).toLinearMap triangle := by
  have pos := (realizes hv hw).positive
  rw [HalfTemplate.base_range] at pos
  exact pos

theorem injective : InjOn (F (chart hv hw).toLinearMap) triangle :=
  Projection.injOn_of_homogeneous (chart hv hw).injective (positive hv hw)

theorem image_triangle : F (chart hv hw).toLinearMap '' triangle = convexHull ℝ (range v) := by
  have eq := (realizes hv hw).hull
  rw [HalfTemplate.base_range] at eq
  exact eq

theorem image_node (r) : F (chart hv hw).toLinearMap (node r) = point v w r := by
  rw [← point_reference]
  apply point_map (base_positive hv hw) (realizes hv hw).vertices hw zero_lt_one
  intro i
  rw [(realizes hv hw).denominators]

theorem image_d : F (chart hv hw).toLinearMap HalfTemplate.d = mid v w := by
  rw [← HalfTemplate.node_outer.2.2.2]
  exact image_node hv hw 3

#print axioms complete_indep
#print axioms complete_succ
#print axioms complete_rational
#print axioms extend_positive
#print axioms extend_rational
#print axioms realizes
#print axioms chart_rational
#print axioms base_positive
#print axioms positive
#print axioms injective
#print axioms image_triangle
#print axioms image_node
#print axioms image_d
end
end PolyHex.WeightedHalf
