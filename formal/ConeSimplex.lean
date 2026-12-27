import TheoremOne
import Cone

/-!
  Coning a frontier triangle from a strictly visible point (§2).
  A convex patch contained in the frontier of a closed set cannot have the
  apex in its affine span. A signed affine combination for the apex would
  produce two points of the patch with one strictly between the apex and
  the other. This contradicts visibility, without convexity of the solid.
-/

namespace PolyHex.ConeSimplex
noncomputable section
open Set Cubical

variable {K : Set X} {z : X}

/-- Add strictly positive weights to a signed affine combination to make
    both sets of normalized weights positive. The two resulting points lie
    in the same convex hull and one lies on a short segment from z. -/
theorem span_witness {ι : Type*} {p : ι → X} (h : z ∈ affineSpan ℝ (range p)) :
    ∃ y ∈ convexHull ℝ (range p), ∃ r ∈ Ioo (0 : ℝ) 1,
      (1 - r) • z + r • y ∈ convexHull ℝ (range p) := by
  obtain ⟨s,w,hw,hz⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ X).mp h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hz
  have hs : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hw
    exact zero_ne_one hw
  let u := fun i => |w i| + 1
  let B := ∑ i ∈ s, u i
  have hu (i) : 0 < u i := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hB : 0 < B := Finset.sum_pos (fun i _ => hu i) hs
  have hC : 0 < 1 + B := add_pos one_pos hB
  have hm (i) : 0 < w i + u i := by
    unfold u
    linarith only [neg_le_abs (w i)]
  have hsum : ∑ i ∈ s, (w i + u i) = 1 + B := by rw [Finset.sum_add_distrib, hw]
  have hpoints : ∀ i ∈ s, p i ∈ convexHull ℝ (range p) :=
    fun i _ => subset_convexHull ℝ _ (mem_range_self i)
  have hconv := convex_convexHull ℝ (range p)
  have hy := hconv.centerMass_mem (fun i _ => (hu i).le) hB hpoints
  have hx := hconv.centerMass_mem (w := fun i => w i + u i)
    (fun i _ => (hm i).le) (hsum.symm ▸ hC) hpoints
  refine ⟨_,hy,B/(1+B),⟨div_pos hB hC,(div_lt_one hC).mpr (lt_add_of_pos_left B one_pos)⟩,?_⟩
  have hr : 1 - B/(1+B) = (1+B)⁻¹ := by
    calc
      _ = (1+B)/(1+B) - B/(1+B) := by rw [div_self hC.ne']
      _ = _ := by rw [div_sub_div_same, add_sub_cancel_right, inv_eq_one_div]
  have hu' : B • s.centerMass u p = ∑ i ∈ s, u i • p i :=
    smul_inv_smul₀ hB.ne' _
  have he : s.centerMass (fun i => w i + u i) p = (1 - B/(1+B)) • z + (B/(1+B)) • s.centerMass u p := by
    rw [hr,div_eq_inv_mul,mul_smul,hu',hz,← smul_add,Finset.centerMass,hsum]
    simp only [add_smul,Finset.sum_add_distrib]
  exact he ▸ hx

theorem apex_avoids_hull_span {ι : Type*} {p : ι → X} (hv : Cone.Visible K z)
    (hK : convexHull ℝ (range p) ⊆ K)
    (hA : convexHull ℝ (range p) ⊆ frontier K) :
    z ∉ affineSpan ℝ (range p) := by
  intro h
  obtain ⟨y,hy,r,hr,hx⟩ := span_witness h
  exact (hA hx).2 (hv y (hK hy) r ⟨hr.1.le,hr.2⟩)

theorem independent_cons_of_not_mem {n : ℕ} {t : Fin n → X}
    (ht : AffineIndependent ℝ t) (h : z ∉ affineSpan ℝ (range t)) :
    AffineIndependent ℝ (Fin.cons (α := fun _ : Fin (n+1) => X) z t) := by
  apply AffineIndependent.affineIndependent_of_not_mem_span (i := 0)
  · apply (affineIndependent_equiv (finSuccAboveEquiv 0)).mp
    simpa only [Function.comp_def, finSuccAboveEquiv_apply, Fin.succAbove_zero, Fin.cons_succ] using ht
  · rw [Fin.cons_zero]
    intro he
    apply h
    refine affineSpan_mono ℝ ?_ he
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr hi
    exact ⟨j,by rw [Fin.cons_succ]⟩

variable {t : Fin 3 → X}

/-- In the coning setup, the apex lies off the plane of the triangle.
    The argument in apex_avoids_hull_span also works for degenerate patches. -/
theorem apex_not_span (hc : IsClosed K) (_hz : z ∈ K) (hv : Cone.Visible K z)
    (_ht : AffineIndependent ℝ t) (hA : convexHull ℝ (range t) ⊆ frontier K) :
    z ∉ affineSpan ℝ (range t) :=
  apex_avoids_hull_span hv (hA.trans hc.frontier_subset) hA

/-- The four coordinates used by Compatible give a nondegenerate tetrahedron. -/
theorem affine_cons (hc : IsClosed K) (hz : z ∈ K) (hv : Cone.Visible K z)
    (ht : AffineIndependent ℝ t) (hA : convexHull ℝ (range t) ⊆ frontier K) :
    AffineIndependent ℝ (Fin.cons (α := fun _ : Fin 4 => X) z t) :=
  independent_cons_of_not_mem ht (apex_not_span hc hz hv ht hA)

#print axioms span_witness
#print axioms apex_avoids_hull_span
#print axioms independent_cons_of_not_mem
#print axioms apex_not_span
#print axioms affine_cons

end
end PolyHex.ConeSimplex
