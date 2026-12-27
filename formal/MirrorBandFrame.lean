import MirrorBandPlanes
import HalfFacets
import ConeSimplex

/-!
# A four-point frame for the projective transfer of a band

Choose three consecutive positions of the first parallelogram and
a point off its plane on the second cap. A common linear equivalence
is fixed by the four requested homogeneous factors.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed HexSupport
open Rational (Scalar Coords)
open RealWeights (lift lift_coord lift_last)
noncomputable section

abbrev Row := Fin 4 → X
def frame (x y : Row) : Row := Fin.cons (y 0) ![x 0,x 1,x 3]
def factors (μ : ℝ) : Fin 4 → ℝ := ![μ,1,1,1]

theorem factors_pos {μ : ℝ} (h : 0 < μ) (i) : 0 < factors μ i := by
  fin_cases i <;> simp [factors,h]

theorem factors_rat {μ : ℝ} (h : Scalar μ) : Coords (factors μ) := by
  intro i
  fin_cases i
  · exact h
  all_goals exact Scalar.one

theorem frame_rat {x y : Row} (rx : ∀ i, RationalPoint (x i)) (ry : ∀ i, RationalPoint (y i))
    (i) : RationalPoint (frame x y i) := by
  fin_cases i
  · exact ry 0
  · exact rx 0
  · exact rx 1
  · exact rx 3

private theorem frame_indep (x y : Row) (Q : Quad) (h : Q.v = x) (L : X →ₗ[ℝ] ℝ) (d : ℝ)
    (eq : ∀ i, L (x i) = d) (lt : d < L (y 0)) : AffineIndependent ℝ (frame x y) := by
  have tri : AffineIndependent ℝ ![x 0,x 1,x 3] := by
    rw [← h]
    exact Q.three 0 1 3 (by decide) (by decide) (by decide)
  apply ConeSimplex.independent_cons_of_not_mem tri
  intro hit
  obtain ⟨s,w,mass,he⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ X).mp hit
  rw [Finset.affineCombination_eq_linear_combination _ _ _ mass] at he
  have atp (i) : L (![x 0,x 1,x 3] i) = d := by
    fin_cases i <;> simp [eq]
  apply lt.ne'
  rw [he,map_sum]
  simp_rw [map_smul,smul_eq_mul,atp]
  rw [← Finset.sum_mul,mass,one_mul]

theorem frame_target {x y : Row} (p : Planes (stack x y)) :
    AffineIndependent ℝ (frame x y) := by
  refine frame_indep x y (p.quad 4) ?_ (p.cut 4) (p.rhs 4) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact p.eq 4 (false,false,false) (by decide)
    · exact p.eq 4 (true,false,false) (by decide)
    · exact p.eq 4 (true,true,false) (by decide)
    · exact p.eq 4 (false,true,false) (by decide)
  · exact p.pos 4 (false,false,true) (by decide)

theorem Model.frame_source (D : Model) :
    AffineIndependent ℝ (frame D.hi D.lo) := by
  let p := D.planes true
  refine frame_indep D.hi D.lo (p.quad 5) ?_ (p.cut 5) (p.rhs 5) ?_ ?_
  · funext i
    fin_cases i <;> rfl
  · intro i
    fin_cases i
    · exact p.eq 5 (false,false,true) (by decide)
    · exact p.eq 5 (true,false,true) (by decide)
    · exact p.eq 5 (true,true,true) (by decide)
    · exact p.eq 5 (false,true,true) (by decide)
  · exact p.pos 5 (false,false,false) (by decide)

theorem lift_parallelogram {x : Row} (h : x 0 + x 2 = x 1 + x 3) :
    lift (x 0) + lift (x 2) = lift (x 1) + lift (x 3) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change lift (x 0) 3 + lift (x 2) 3 = lift (x 1) 3 + lift (x 3) 3
    simp only [lift_last]
  · simp only [Pi.add_apply,lift_coord]
    exact congrFun h j

theorem Model.parallel_hi (D : Model) : D.hi 0 + D.hi 2 = D.hi 1 + D.hi 3 := by
  rw [hi,hi,hi,hi,← map_add,← map_add]
  apply congrArg Reflection.flat
  apply Prod.ext
  · funext i
    fin_cases i <;> norm_num [base,xy,sign]
  · change (D.c + D.a * (-1) + D.b * (-1)) + (D.c + D.a * 1 + D.b * 1) =
      (D.c + D.a * 1 + D.b * (-1)) + (D.c + D.a * (-1) + D.b * 1)
    ring

theorem Model.column_ratio (D : Model) (i : Fin 4) :
    D.height (base 0) • (lift (D.lo i) - lift (D.hi i)) =
    D.height (base i) • (lift (D.lo 0) - lift (D.hi 0)) := by
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change D.height _ * (lift _ 3 - lift _ 3) = D.height _ * (lift _ 3 - lift _ 3)
    simp only [lift_last,sub_self,mul_zero]
  · simp only [Pi.smul_apply,Pi.sub_apply,lift_coord,smul_eq_mul]
    fin_cases k
    · change D.height _ * (base i 0 - base i 0) = D.height _ * (base 0 0 - base 0 0)
      rw [sub_self,sub_self,mul_zero,mul_zero]
    · change D.height _ * (base i 1 - base i 1) = D.height _ * (base 0 1 - base 0 1)
      rw [sub_self,sub_self,mul_zero,mul_zero]
    · change D.height _ * (-D.height (base i) - D.height (base i)) =
        D.height _ * (-D.height (base 0) - D.height (base 0))
      ring

#print axioms factors_pos
#print axioms factors_rat
#print axioms frame_rat
#print axioms frame_target
#print axioms Model.frame_source
#print axioms lift_parallelogram
#print axioms Model.parallel_hi
#print axioms Model.column_ratio
end
end PolyHex.MirrorBand
