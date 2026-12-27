import HexBasis

/-!
# Crossing of the two diagonals on each cubical face

Use the two edge directions at the first corner. The opposite corner
has strictly positive coefficients in this frame. A supporting plane
through that opposite corner forces their sum to exceed one.
-/
namespace PolyHex.HexSupport.Planes
open Set Cubical CubeExample

private theorem crossing {u v x y : X} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (eq : a • (x-u) + b • (y-u) = v-u)
    (L : X →ₗ[ℝ] ℝ) (first : L v < L u) (same : L x = L v) (last : L v < L y) :
    (openSegment ℝ u v ∩ openSegment ℝ x y).Nonempty := by
  have big : 1 < a+b := by
    have image := congrArg L eq
    simp only [map_add,map_smul,map_sub,smul_eq_mul,same] at image
    by_contra! small
    have weak := mul_nonneg (sub_nonneg.mpr small) (sub_nonneg.mpr first.le)
    have strict := mul_pos hb (sub_pos.mpr last)
    linarith only [image,weak,strict]
  have sum := add_pos ha hb
  have relation : a • x + b • y = (a+b-1) • u + v := by
    funext j
    have h := congrFun eq j
    simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Pi.sub_apply] at h ⊢
    linarith only [h]
  refine ⟨_,⟨(a+b-1)/(a+b),1/(a+b),div_pos (sub_pos.mpr big) sum,
    div_pos one_pos sum,?_,rfl⟩,⟨a/(a+b),b/(a+b),div_pos ha sum,div_pos hb sum,?_,?_⟩⟩
  · rw [← add_div,sub_add_cancel,div_self sum.ne']
  · rw [← add_div,div_self sum.ne']
  · simp only [div_eq_inv_mul,mul_smul,one_smul,← smul_add,relation]

private def leftAxis : Fin 6 → Fin 3 := ![1,1,0,0,0,0]
private def rightAxis : Fin 6 → Fin 3 := ![2,2,2,2,1,1]

private theorem ordered_sum (f : Fin 6) (g : Fin 3 → X) :
    ∑ i, g i = g (leftAxis f) + g (rightAxis f) + g (axis f) := by
  rw [Fin.sum_univ_three]
  have first : g 0 + g 1 + g 2 = g 1 + g 2 + g 0 := by rw [add_assoc,add_comm]
  have second : g 0 + g 1 + g 2 = g 0 + g 2 + g 1 := add_right_comm _ _ _
  fin_cases f
  · exact first
  · exact first
  · exact second
  · exact second
  · rfl
  · rfl

private theorem table : ∀ f : Fin 6,
    flip (cycle f 0) (leftAxis f) = cycle f 1 ∧
    flip (cycle f 0) (rightAxis f) = cycle f 3 ∧
    On (wall (cycle f 0) (axis f)) (cycle f 2) ∧
    ¬ On (wall (cycle f 0) (leftAxis f)) (cycle f 2) ∧
    ¬ On (wall (cycle f 0) (rightAxis f)) (cycle f 2) ∧
    ¬ On (wall (cycle f 2) (leftAxis f)) (cycle f 0) ∧
    On (wall (cycle f 2) (leftAxis f)) (cycle f 1) ∧
    ¬ On (wall (cycle f 2) (leftAxis f)) (cycle f 3) := by decide

variable {p : Corner → X} (P : Planes p)

include P in
theorem diagonals (f : Fin 6) :
    (openSegment ℝ (p (cycle f 0)) (p (cycle f 2)) ∩
     openSegment ℝ (p (cycle f 1)) (p (cycle f 3))).Nonempty := by
  obtain ⟨x,y,flat,hx,hy,first,same,last⟩ := table f
  have eq := P.decompose (cycle f 0) (p (cycle f 2))
  rw [ordered_sum f,P.ratio_zero flat,zero_smul,add_zero,axisVec,axisVec,x,y] at eq
  let k := wall (cycle f 2) (leftAxis f)
  have at_v : P.cut k (p (cycle f 2)) = P.rhs k := P.eq _ _ (wall_on _ _)
  exact crossing (P.ratio_pos hx) (P.ratio_pos hy) eq (P.cut k)
    (at_v.trans_lt (P.pos _ _ first)) ((P.eq _ _ same).trans at_v.symm)
    (at_v.trans_lt (P.pos _ _ last))

#print axioms crossing
#print axioms ordered_sum
#print axioms table
#print axioms diagonals

end PolyHex.HexSupport.Planes
