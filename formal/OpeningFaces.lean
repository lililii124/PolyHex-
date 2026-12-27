import OpeningCharts
import ApertureFaces

/-!
# Closed faces of an opening in physical coordinates

An invertible chart transports the full reference subdivision.
Distinct pieces meet in proper extreme subsets on both sides.
-/

namespace PolyHex.Prescribed.OpeningChart
open Set Cubical RealWeights
variable {S : Set X} {x : X} {u : X → ℝ} (C : OpeningChart S x u)

noncomputable def tile (i : Aperture.Tile) : Set X :=
  Projection.F C.e.toLinearMap '' Aperture.tile C.ref i

theorem tile_none : C.tile none = C.cap := rfl

theorem tile_some (k : Fin 7) : C.tile (some k) = C.ring k := rfl

theorem ref_independent : AffineIndependent ℝ C.ref := by
  apply affineIndependent_iff.mpr
  intro s w mass hw i hi
  have zero : ∑ j ∈ s, w j • lift (C.ref j) = 0 := by
    funext a
    refine Fin.lastCases ?_ (fun k => ?_) a
    · change (∑ j ∈ s, w j • lift (C.ref j)) 3 = 0
      simpa only [Finset.sum_apply,Pi.smul_apply,lift_last,smul_eq_mul,mul_one] using mass
    · simpa only [Finset.sum_apply,Pi.smul_apply,lift_coord,Pi.zero_apply] using congrFun hw k
  have rel := congrArg C.e.toLinearMap zero
  simp only [map_sum,map_smul,C.realizes.homogeneous,smul_smul,map_zero] at rel
  have h := (linearIndependent_iff'.mp (Frame.lift_independent C.ind)) s
    (fun j => w j * u (C.target j)) rel i hi
  exact (mul_eq_zero.mp h).resolve_right (C.pos i).ne'

theorem tile_cover : (⋃ i, C.tile i) = S := by
  unfold tile
  rw [← image_iUnion,← Aperture.tile_cover]
  exact C.image_tri

theorem tile_contact (i j : Aperture.Tile) (ne : i ≠ j) :
    IsExtreme ℝ (C.tile i) (C.tile i ∩ C.tile j) ∧ ¬ C.tile i ⊆ C.tile j := by
  have sub (k) : Aperture.tile C.ref k ⊆ Tri C.ref :=
    (subset_iUnion (Aperture.tile C.ref) k).trans (Aperture.tile_cover C.ref).symm.subset
  have cv : Convex ℝ (Aperture.tile C.ref i) := by
    cases i <;> exact convex_convexHull ℝ _
  have pos : Projection.PositiveOn C.e.toLinearMap (Aperture.tile C.ref i) :=
    fun _ h => C.positive_on (sub i h)
  obtain ⟨ex,proper⟩ := Aperture.proper_contact C.ref_independent ne
  unfold tile
  rw [← C.injective_on.image_inter (sub i) (sub j)]
  refine ⟨(Projection.image_isExtreme_iff pos (C.injective_on.mono (sub i)) cv
    inter_subset_left).mpr ex,?_⟩
  intro le
  exact proper (fun _ hx => (C.injective_on.mem_image_iff (sub j) (sub i hx)).mp
    (le (mem_image_of_mem _ hx)))

#print axioms tile_none
#print axioms tile_some
#print axioms ref_independent
#print axioms tile_cover
#print axioms tile_contact

end PolyHex.Prescribed.OpeningChart
