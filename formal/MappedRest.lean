import ProjectInterior
import Frame
import TheoremOne

/-!
# Projective images of closed remainders and tetrahedral covers

Positivity is only needed on the parent. The removed set may touch its
boundary, and the closed remainder need not be convex. Each tetrahedron
keeps its index and the order of its four vertices in the target chart.
-/
namespace PolyHex
open Set Prescribed

namespace Projection
open RealWeights (lift lift_last lift_coord)

variable (e : H ≃ₗ[ℝ] H) {s U : Set X}

theorem image_rest (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s) (hU : U ⊆ s) :
    F e.toLinearMap '' closure (interior s \ U) =
      closure (interior (F e.toLinearMap '' s) \ F e.toLinearMap '' U) := by
  have sub : closure (interior s \ U) ⊆ s :=
    closure_minimal (diff_subset.trans interior_subset) hs.isClosed
  have hi := injOn_of_homogeneous e.injective hp
  rw [image_closure_of_isCompact (hs.of_isClosed_subset isClosed_closure sub)
      ((continuousOn_F hp).mono sub), (hi.mono interior_subset).image_diff,
    hi.image_inter interior_subset hU, diff_self_inter, image_interior e hp]

/-- Projecting a lifted family rescales each vector by its inverse denominator. -/
theorem image_affineIndependent {ι : Type*} {v : ι → X}
    (hp : PositiveOn e.toLinearMap (range v)) (hv : AffineIndependent ℝ v) :
    AffineIndependent ℝ (F e.toLinearMap ∘ v) := by
  let w : ι → ℝˣ := fun i =>
    Units.mk0 (D e.toLinearMap (v i))⁻¹ (inv_ne_zero (hp (mem_range_self i)).ne')
  have ind := ((Frame.lift_independent hv).map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)).units_smul w
  have eq : (fun i => lift ((F e.toLinearMap ∘ v) i)) =
      w • (e.toLinearMap ∘ (fun i => lift (v i))) :=
    funext (fun i => RealWeights.lift_of_projection _ (hp (mem_range_self i)))
  rw [← eq] at ind
  apply affineIndependent_iff.mpr
  intro t a mass rel
  apply linearIndependent_iff'.mp ind t a
  funext j
  refine Fin.lastCases ?_ (fun k => ?_) j
  · change (∑ i ∈ t, a i • lift ((F e.toLinearMap ∘ v) i)) 3 = 0
    simpa only [Finset.sum_apply, Pi.smul_apply, lift_last, smul_eq_mul, mul_one] using mass
  · simpa only [Finset.sum_apply, Pi.smul_apply, lift_coord, Pi.zero_apply] using congrFun rel k

theorem image_tet {v : Fin 4 → X} (hp : PositiveOn e.toLinearMap (range v)) :
    F e.toLinearMap '' Tet v = Tet (F e.toLinearMap ∘ v) := by
  rw [Tet,Tet,image_convexHull hp,range_comp]

#print axioms image_rest
#print axioms image_affineIndependent
#print axioms image_tet
end Projection

open Projection

/-- An indexed tetrahedral cover with distinct full cells meeting in common faces. -/
structure TetCover (n : ℕ) (R : Set X) where
  v : Fin n → Fin 4 → X
  rank : ∀ i, AffineIndependent ℝ (v i)
  meet : ∀ i j, IsExtreme ℝ (Tet (v i)) (Tet (v i) ∩ Tet (v j))
  unique : Function.Injective (fun i => Tet (v i))
  cover : (⋃ i, Tet (v i)) = R

#print axioms TetCover

namespace TetCover
noncomputable section

variable {n : ℕ} {R s U : Set X}

theorem subset (C : TetCover n R) (i : Fin n) : Tet (C.v i) ⊆ R :=
  (subset_iUnion (fun j => Tet (C.v j)) i).trans C.cover.subset

def map (C : TetCover n R) (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s)
    (hR : R ⊆ s) : TetCover n (F e.toLinearMap '' R) := by
  have pos : PositiveOn e.toLinearMap R := fun _ hx => hp (hR hx)
  have hi := injOn_of_homogeneous e.injective pos
  have hv (i) : PositiveOn e.toLinearMap (range (C.v i)) :=
    fun _ hx => pos (C.subset i (subset_convexHull ℝ _ hx))
  have tr := transport_complex (fun i => Tet (C.v i)) pos hi C.cover
    (fun _ => convex_convexHull ℝ _) C.meet
  refine ⟨fun i => F e.toLinearMap ∘ C.v i,
    fun i => image_affineIndependent e (hv i) (C.rank i), ?_, ?_, ?_⟩
  · intro i j
    rw [← image_tet e (hv i), ← image_tet e (hv j)]
    exact (tr.2.2 i j).2
  · intro i j eq
    apply C.unique
    exact (hi.image_eq_image_iff (C.subset i) (C.subset j)).mp
      ((image_tet e (hv i)).trans (eq.trans (image_tet e (hv j)).symm))
  · simp_rw [← image_tet e (hv _)]
    exact tr.1

theorem map_tet (C : TetCover n R) (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s)
    (hR : R ⊆ s) (i : Fin n) :
    Tet ((C.map e hp hR).v i) = F e.toLinearMap '' Tet (C.v i) :=
  (image_tet e (v := C.v i)
    (fun _ hx => hp (hR (C.subset i (subset_convexHull ℝ _ hx))))).symm

def mapRest (C : TetCover n (closure (interior s \ U))) (e : H ≃ₗ[ℝ] H)
    (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s) (hU : U ⊆ s) :
    TetCover n (closure (interior (F e.toLinearMap '' s) \ F e.toLinearMap '' U)) :=
  let B := C.map e hp (closure_minimal (diff_subset.trans interior_subset) hs.isClosed)
  ⟨B.v, B.rank, B.meet, B.unique, B.cover.trans (image_rest e hp hs hU)⟩

#print axioms subset
#print axioms map
#print axioms map_tet
#print axioms mapRest

end
end TetCover
end PolyHex
