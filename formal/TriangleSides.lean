import TriangleNeighbors
import Mathlib.Tactic.Abel

/-!
# Two sides of a triangular interface

An interior point of each full-dimensional cell determines a side of
the plane of the triangle. Two cells on the same side intersect away
from that plane. The proof translates points at equal height and uses
the affine span of the shared triangle.
-/
namespace PolyHex.Prescribed.TriangleNeighbors
open Cubical Set TrianglePlanes

theorem plane {t : Fin 3 → X} (ind : AffineIndependent ℝ t) :
    ∃ (L : X →ₗ[ℝ] ℝ) (c : ℝ), L ≠ 0 ∧
      (∀ x ∈ Tri t, L x = c) ∧ ∀ x, L x = c → x ∈ affineSpan ℝ (range t) := by
  obtain ⟨z,_,hi⟩ := fourth t ind
  refine ⟨L hi 0,d hi 0,nonzero hi 0,fun x hx => ((base_test hi x).mp hx).2,?_⟩
  intro x h
  have zero := (equation hi x 0).symm.trans (sub_eq_zero.mpr h)
  let w : Fin 3 → ℝ := fun i => bary hi x i.succ
  have total : ∑ i, w i = 1 := by
    have m := mass hi x
    rw [Fin.sum_univ_succ,zero,zero_add] at m
    exact m
  have sum : ∑ i, w i • t i = x := by
    have ev := evaluation hi x
    rw [StellarMap.evaluate_apply,Fin.sum_univ_succ,zero,zero_smul,zero_add] at ev
    simpa only [Fin.cons_succ,w] using ev
  have inSpan := affineCombination_mem_affineSpan total t
  rw [Finset.affineCombination_eq_linear_combination _ _ _ total,sum] at inSpan
  exact inSpan

variable {A B : Set X} {t : Fin 3 → X} {L : X →ₗ[ℝ] ℝ} {c : ℝ}

theorem translate {x y : X} (hx : x ∈ A) (hy : y ∈ B)
    (suba : Tri t ⊆ A) (subb : Tri t ⊆ B)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (contact : IsExtreme ℝ A (A ∩ B))
    (level : L x = L y) (flat : ∀ p ∈ Tri t, L p = c)
    (span : ∀ p, L p = c → p ∈ affineSpan ℝ (range t)) : x ∈ B := by
  let z := t 0
  have hz : z ∈ Tri t := subset_convexHull ℝ _ (mem_range_self _)
  have h := span (z+(x-y)) (by rw [map_add,map_sub,level,sub_self,add_zero,flat _ hz])
  obtain ⟨q,hq,s,hs,hit⟩ := ConeSimplex.span_witness h
  let a := 1-s
  let p := a • z + s • q
  have ha : 0 < a := sub_pos.mpr hs.2
  have hp : p ∈ Tri t :=
    (convex_convexHull ℝ _ ) hz hq ha.le hs.1.le (sub_add_cancel 1 s)
  have pu : p + a • (x-y) ∈ Tri t := by
    rw [show p + a • (x-y) = a • (z+(x-y)) + s • q by
      unfold p; rw [smul_add,add_right_comm]]
    exact hit
  have den : 0 < a+1 := add_pos ha one_pos
  have total : a/(a+1) + 1/(a+1) = 1 := by rw [← add_div,div_self den.ne']
  have seg : (a/(a+1)) • x + (1/(a+1) : ℝ) • p ∈ openSegment ℝ x p :=
    ⟨_,_,div_pos ha den,one_div_pos.mpr den,total,rfl⟩
  have hitB := cb hy (subb pu) (div_pos ha den).le (one_div_pos.mpr den).le total
  have pair : (a/(a+1)) • y + (1/(a+1) : ℝ) • (p + a • (x-y)) =
      (a/(a+1)) • x + (1/(a+1) : ℝ) • p := by
    rw [smul_add,smul_smul,one_div,← div_eq_inv_mul,smul_sub]
    abel
  rw [pair] at hitB
  exact (contact.2 hx (suba hp) ⟨ca.openSegment_subset hx (suba hp) seg,hitB⟩ seg).1.2

theorem scale_inside (sub : Tri t ⊆ A) (cv : Convex ℝ A) (flat : ∀ x ∈ Tri t, L x = c)
    {x : X} (hx : x ∈ interior A) {d : ℝ} (cd : c < d) (dx : d < L x) :
    ∃ y ∈ interior A, L y = d := by
  let a := (d-c)/(L x-c)
  have pos : 0 < L x - c := sub_pos.mpr (cd.trans dx)
  have pa : 0 < a := div_pos (sub_pos.mpr cd) pos
  have lt : a < 1 := (div_lt_one pos).mpr (sub_lt_sub_right dx c)
  have hz : t 0 ∈ Tri t := subset_convexHull ℝ _ (mem_range_self 0)
  refine ⟨(1-a) • t 0 + a • x,cv.openSegment_self_interior_subset_interior (sub hz) hx
    ⟨1-a,a,sub_pos.mpr lt,pa,sub_add_cancel _ _,rfl⟩,?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,flat _ hz]
  have eq : a * (L x-c) = d-c := div_mul_cancel₀ _ pos.ne'
  linarith only [eq]

theorem shared_interior (suba : Tri t ⊆ A) (subb : Tri t ⊆ B)
    (ca : Convex ℝ A) (cb : Convex ℝ B) (contact : IsExtreme ℝ A (A ∩ B))
    (flat : ∀ p ∈ Tri t, L p = c)
    (span : ∀ p, L p = c → p ∈ affineSpan ℝ (range t))
    (highA : ∃ x ∈ interior A, c < L x) (highB : ∃ y ∈ interior B, c < L y) :
    (interior A ∩ B).Nonempty := by
  obtain ⟨x,hx,px⟩ := highA
  obtain ⟨y,hy,py⟩ := highB
  obtain ⟨d,lo,hi⟩ := exists_between (lt_min px py)
  obtain ⟨u,hu,lu⟩ := scale_inside suba ca flat hx lo (lt_min_iff.mp hi).1
  obtain ⟨w,hw,lw⟩ := scale_inside subb cb flat hy lo (lt_min_iff.mp hi).2
  exact ⟨u,hu,translate (interior_subset hu) (interior_subset hw) suba subb ca cb contact
    (lu.trans lw.symm) flat span⟩

#print axioms scale_inside
#print axioms shared_interior
#print axioms plane
#print axioms translate

end PolyHex.Prescribed.TriangleNeighbors
