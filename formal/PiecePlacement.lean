import PieceCharts
import MirrorTetStandard

/-! The exchange equation places all four weighted triangles simultaneously. -/
namespace PolyHex.LocalSplit
open Set RealWeights
open Prescribed (HexFilling RationalPoint)
open Projection (D F)
open MirrorTet (source sourceSlot sourceNet unitWeights_pos factor)
noncomputable section
variable {v : Tet} (hv : AffineIndependent ℝ v) (p : PieceR)

def placement := MirrorTet.chart v hv (chartWeights p) (chart_pos p)

def placed : HexFilling (hull v) (Fin 86) :=
  MirrorTet.realize (singletons_pos p) v hv (chartWeights p) (chart_pos p)

theorem denominators (k i) :
    D (placement hv p).toLinearMap (source k i) = chartWeights p (sourceSlot k i) :=
  (MirrorTet.chart_realizes v hv _ (chart_pos p)).denominators (sourceSlot k i)

theorem locations (k i) :
    F (placement hv p).toLinearMap (source k i) = target v k i := by
  rw [target_eq]
  exact (MirrorTet.chart_realizes v hv _ (chart_pos p)).vertices (sourceSlot k i)

theorem placed_rat (rv : ∀ i, RationalPoint (v i)) (rp : PieceRat p) :
    (placed hv p).Rational :=
  MirrorTet.realize_rational (singletons_pos p) v hv (chartWeights p) (chart_pos p)
    rp.ratios rv rp.chart

variable (ex : ratio p.g p.overE)

theorem template_image (k r) :
    F (placement hv p).toLinearMap '' ((sourceNet (singletons_pos p) k).g r).body =
      ((WeightedTriangle.net (target_independent hv k) (face_weights_pos p ex k)).g r).body := by
  apply WeightedTriangle.net_map (MirrorTet.source_indep k)
    (unitWeights_pos (singletons_pos p (factor k))) (target_independent hv k)
    (face_weights_pos p ex k) _ (locations hv p k) (one_pos : (0:ℝ) < 1) _ r
  · intro i
    rw [denominators]
    exact chart_pos p _
  · intro i
    rw [denominators,one_mul,compatibility p ex]

include ex in
theorem placed_prescribes : Prescribes (placed hv p) v p := by
  apply all_prescribed
  intro k
  refine ⟨target_independent hv k,face_weights_pos p ex k,fun r => ?_⟩
  rw [← template_image hv p ex k r]
  exact MirrorTet.realize_facet (singletons_pos p) v hv (chartWeights p) (chart_pos p) k r

theorem placed_boundary (S) :
    ((placed hv p).HasFacet S ∧ S ⊆ frontier (hull v)) ↔
      ∃ k r, S = ((WeightedTriangle.net (target_independent hv k)
        (face_weights_pos p ex k)).g r).body := by
  simp only [← template_image hv p ex]
  exact MirrorTet.realize_exact (singletons_pos p) v hv _ (chart_pos p) S

#print axioms placement
#print axioms placed
#print axioms denominators
#print axioms locations
#print axioms placed_rat
#print axioms template_image
#print axioms placed_prescribes
#print axioms placed_boundary
end
end PolyHex.LocalSplit
