import RouteRational
import TurnTransport

/-!
# Rational matrices for the tetrahedral passages and pyramid turns

On the routed side of a pyramid the two base weights and the apex
weight are prescribed. The homogeneous diagonal relation determines
the two remaining base weights from these values. This argument works
for either ordering of the marked edge and any admissible turn chart.
-/
namespace PolyHex.Rational
open Prescribed Cubical Frame RealWeights

theorem reference_tetra (j : Fin 4) : RationalPoint (referenceTetra j) := by
  intro i
  fin_cases j <;> fin_cases i <;> first | exact Scalar.zero | exact Scalar.one

theorem reference_pyramid (j : Fin 5) : RationalPoint (referencePyramid j) := by
  intro i
  have pos : Scalar 72 := ⟨72,by norm_num⟩
  have neg : Scalar (-72) := ⟨-72,by norm_num⟩
  fin_cases j <;> fin_cases i <;> first | exact Scalar.zero | exact pos | exact neg

private theorem fourth_weight {M : Projection.Hom} {v : Fin 5 → X} {w : Fin 5 → ℝ}
    (h : Realizes M referencePyramid v w) (ne : v 2 ≠ v 3)
    (rat : ∀ j, RationalPoint (v j)) (a : Scalar (w 0)) (b : Scalar (w 1)) :
    Scalar (w 2) := by
  have diag := congrArg M (lift_parallelogram referencePyramid_diagonals)
  rw [map_add,map_add,h.homogeneous,h.homogeneous,h.homogeneous,h.homogeneous] at diag
  obtain ⟨i,diff⟩ : ∃ i, v 2 i ≠ v 3 i := Function.ne_iff.mp ne
  have mass := congrFun diag 3
  have coord := congrFun diag i.castSucc
  simp only [Pi.add_apply,Pi.smul_apply,lift_last,smul_eq_mul,mul_one] at mass
  simp only [Pi.add_apply,Pi.smul_apply,lift_coord,smul_eq_mul] at coord
  have eq : w 2 = (w 1 * (v 1 i - v 3 i) - w 0 * (v 0 i - v 3 i)) /
      (v 2 i - v 3 i) := by
    apply (eq_div_iff (sub_ne_zero.mpr diff)).mpr
    linarith only [coord,congrArg (fun x => x * v 3 i) mass]
  rw [eq]
  have rx (j) : Scalar (v j i) := rat j i
  exact ((b.mul ((rx 1).sub (rx 3))).sub
    (a.mul ((rx 0).sub (rx 3)))).div ((rx 2).sub (rx 3))

theorem pyramid_chart {M : Projection.Hom} {v : Fin 5 → X} {w : Fin 5 → ℝ}
    (h : Realizes M referencePyramid v w) (rat : ∀ j, RationalPoint (v j))
    (a : Scalar (w 0)) (b : Scalar (w 1)) (c : Scalar (w 4)) : RationalMap M := by
  have distinct : v 2 ≠ v 3 := by
    intro he
    have inj := Projection.injOn_of_homogeneous h.injective h.positive
    have eq := inj (subset_convexHull ℝ _ (Set.mem_range_self 2))
      (subset_convexHull ℝ _ (Set.mem_range_self 3))
      ((h.vertices 2).trans (he.trans (h.vertices 3).symm))
    have impossible : (72 : ℝ) = -72 := congrFun eq 0
    norm_num at impossible
  have d := fourth_weight h distinct rat a b
  apply rational_frame (M := M) (q := framePart v) (w := framePart w)
    referencePyramid_independent
  · intro j
    fin_cases j
    · exact reference_pyramid 0
    · exact reference_pyramid 1
    · exact reference_pyramid 2
    · exact reference_pyramid 4
  · intro j
    fin_cases j
    · exact rat 0
    · exact rat 1
    · exact rat 2
    · exact rat 4
  · intro j
    fin_cases j
    · exact a
    · exact b
    · exact d
    · exact c
  · intro j
    fin_cases j
    · exact h.homogeneous 0
    · exact h.homogeneous 1
    · exact h.homogeneous 2
    · exact h.homogeneous 4

#print axioms reference_tetra
#print axioms reference_pyramid
#print axioms pyramid_chart
end PolyHex.Rational

namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks
open Set Cubical
open PolyHex.Rational (Scalar RationalMap)
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S} {f : Fin F}

theorem Passage.rational_map (P : M.Passage A i a y) (ha : A.Rational) (hr : r.Rational) :
    RationalMap P.e.toLinearMap := by
  apply PolyHex.Rational.rational_frame Frame.referenceTetra_independent
    PolyHex.Rational.reference_tetra _ (fun j => ha _ _) P.realizes.homogeneous
  intro j
  rw [P.ordering]
  exact p.port_rational R.split hr i (R.slot i a) (P.perm j)

theorem TurnChart.rational_map (T : M.TurnChart A f) (ha : A.Rational) (hq : Q.Rational) :
    RationalMap T.C.e.toLinearMap := by
  have den (j : Fin 3) : Scalar (Projection.D T.C.e.toLinearMap (Turns.exitTri j)) := by
    rw [← T.source,T.C.denom]
    exact ha _ _
  apply PolyHex.Rational.pyramid_chart T.frame
  · exact fun j => hq.pyramid (p.rational f (mem_univ f)) f _
  · rw [← T.frame.denominators]
    exact den 0
  · rw [← T.frame.denominators]
    exact den 1
  · rw [← T.frame.denominators]
    exact den 2

#print axioms Passage.rational_map
#print axioms TurnChart.rational_map
end PolyHex.Prescribed.Peaks.Retained.RouteMarks
