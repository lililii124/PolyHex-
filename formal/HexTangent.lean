import HexBasis

/-!
# Edges forced by an extreme subset of a hexahedron

Normalize a conical combination of incident edge directions by adding
unit mass at the original corner. The normalized point lies on the
segment between the two given corners. Every positive coordinate
therefore forces the corresponding neighbor into the extreme subset.
-/
namespace PolyHex.HexSupport.Planes
open Cubical Set

private theorem mix (x y : X) {a : ℝ} (pa : 0 < a) (b c : ℝ) :
    (a/c) • (a⁻¹ • x) + (b/c) • y = c⁻¹ • (x + b • y) := by
  rw [smul_smul,div_mul_eq_mul_div,mul_inv_cancel₀ pa.ne',one_div,smul_add,
    smul_smul,div_eq_mul_inv,mul_comm b]

private theorem average_mem {T : Set X} (ct : Convex ℝ T) {x : X} (hx : x ∈ T)
    (y : Fin 3 → X) (hy : ∀ i, y i ∈ T) (w : Fin 3 → ℝ) (nn : ∀ i, 0 ≤ w i)
    (s : Finset (Fin 3)) :
    (1 + ∑ i ∈ s, w i)⁻¹ • (x + ∑ i ∈ s, w i • y i) ∈ T := by
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s fresh ih =>
    let a := 1 + ∑ j ∈ s, w j
    have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun j _ => nn j))
    have pos := add_pos_of_pos_of_nonneg ha (nn i)
    have h := ct ih (hy i) (div_nonneg ha.le pos.le) (div_nonneg (nn i) pos.le)
      (by rw [← add_div,div_self pos.ne'])
    rw [mix _ _ ha] at h
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh,
      add_comm (w i),← add_assoc,add_comm (w i • y i),← add_assoc]
    exact h

variable {p : Corner → X} (P : Planes p)

include P in
theorem neighbor {S : Set X} (cv : Convex ℝ S) (ex : IsExtreme ℝ (body p) S)
    {u v : Corner} (hu : p u ∈ S) (hv : p v ∈ S)
    {i : Fin 3} (h : ¬ On (wall u i) v) : p (flip u i) ∈ S := by
  let w := P.ratio u (p v)
  let y := fun j => p (flip u j)
  let s := Finset.univ.erase i
  let a := 1 + ∑ j ∈ s, w j
  let b := ∑ j, w j
  let c := 1 + b
  have nn : ∀ j, 0 ≤ w j := P.ratio_nonneg u v
  have pos : 0 < w i := P.ratio_pos h
  have ha : 0 < a := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg (fun j _ => nn j))
  have hb : 0 ≤ b := Finset.sum_nonneg (fun j _ => nn j)
  have hc : 0 < c := add_pos_of_pos_of_nonneg one_pos hb
  have mass : a + w i = c := by
    unfold a c b s
    rw [add_assoc,Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have sum : p u + ∑ j, w j • y j = b • p u + p v := by
    have decomp := P.decompose u (p v)
    simp only [axisVec,smul_sub,Finset.sum_sub_distrib,← Finset.sum_smul] at decomp
    change (∑ j, w j • y j) - b • p u = p v - p u at decomp
    rw [sub_eq_iff_eq_add.mp decomp,← add_assoc,add_sub_cancel,add_comm]
  have inside : c⁻¹ • (p u + ∑ j, w j • y j) ∈ S := by
    have h' := cv hu hv (div_nonneg hb hc.le) (div_nonneg zero_le_one hc.le)
      (by rw [← add_div,add_comm b,div_self hc.ne'])
    rw [sum,smul_add,smul_smul,mul_comm _ b,← div_eq_mul_inv]
    rwa [one_div] at h'
  have hy (j : Fin 3) : y j ∈ body p := subset_convexHull ℝ _ (mem_range_self _)
  have rest := average_mem (convex_convexHull ℝ _) (ex.1 hu) y hy w nn s
  refine (ex.2 rest (hy i) inside ⟨a/c,w i/c,div_pos ha hc,div_pos pos hc,?_,?_⟩).2
  · rw [← add_div,mass,div_self hc.ne']
  · rw [mix _ _ ha,add_assoc]
    exact congrArg (fun z => c⁻¹ • (p u + z))
      (Finset.sum_erase_add _ (fun j => w j • y j) (Finset.mem_univ i))

#print axioms neighbor

end PolyHex.HexSupport.Planes
