import MirrorBandFrame

/-!
# A chart for all reference bands

The height at each base vertex is proportional to the corresponding
column displacement in homogeneous coordinates. The same test applies
to parallel columns and to the initial homothety of a turn.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed HexSupport
open Rational (Scalar Coords RationalMap)
open RealWeights (lift lift_coord lift_last)
open Projection (H PositiveOn F)
noncomputable section

def hull (x y : Row) := convexHull ℝ (range x ∪ range y)

theorem hull_eq (x y : Row) : hull x y = body (stack x y) := by
  rw [stack_body,convexHull_convexHull_union_left,convexHull_convexHull_union_right,hull]

structure ColumnData (x y : Row) (μ : ℝ) where
  planes : Planes (stack x y)
  model : Model
  pos : 0 < μ
  first : x 0 + x 2 = x 1 + x 3
  ratio : ∀ i, model.height (base 0) • (μ • lift (y i) - lift (x i)) =
    model.height (base i) • (μ • lift (y 0) - lift (x 0))
  rational : model.Rational
  factor_rat : Scalar μ
  x_rat : ∀ i, RationalPoint (x i)
  y_rat : ∀ i, RationalPoint (y i)

namespace ColumnData
variable {x y : Row} {μ : ℝ} (B : ColumnData x y μ)

def e : H ≃ₗ[ℝ] H :=
  Frame.tetraMap (frame B.model.hi B.model.lo) (frame x y)
    B.model.frame_source (frame_target B.planes) (factors μ) (factors_pos B.pos)

theorem rational_e : RationalMap B.e.toLinearMap :=
  (Rational.tetrahedron B.model.frame_source (frame_target B.planes)
    (frame_rat B.rational.hi B.rational.lo) (frame_rat B.x_rat B.y_rat)
    (factors_rat B.factor_rat) (factors_pos B.pos)).1

theorem realizes :
    Frame.Realizes B.e.toLinearMap (frame B.model.hi B.model.lo) (frame x y) (factors μ) :=
  Frame.tetrahedron _ _ _ _ _ _

theorem high (i) : B.e (lift (B.model.hi i)) = lift (x i) := by
  have h (j : Fin 4) : B.e (lift (frame B.model.hi B.model.lo j)) =
      factors μ j • lift (frame x y j) := B.realizes.homogeneous j
  have a : B.e (lift (B.model.hi 0)) = lift (x 0) := (h 1).trans (one_smul ℝ _)
  have b : B.e (lift (B.model.hi 1)) = lift (x 1) := (h 2).trans (one_smul ℝ _)
  have d : B.e (lift (B.model.hi 3)) = lift (x 3) := (h 3).trans (one_smul ℝ _)
  fin_cases i
  · exact a
  · exact b
  · have eq := congrArg B.e (lift_parallelogram B.model.parallel_hi)
    rw [map_add,map_add,a,b,d,← lift_parallelogram B.first] at eq
    exact add_left_cancel eq
  · exact d

theorem low (i) : B.e (lift (B.model.lo i)) = μ • lift (y i) := by
  have h := congrArg B.e (B.model.column_ratio i)
  have a : B.e (lift (B.model.lo 0)) = μ • lift (y 0) := B.realizes.homogeneous 0
  rw [map_smul,map_smul,map_sub,map_sub,B.high,B.high,a,← B.ratio] at h
  exact sub_left_inj.mp (smul_right_injective H
    (B.model.height_pos (base_mem 0)).ne' h)

theorem hi_chart : Frame.Realizes B.e.toLinearMap B.model.hi x (fun _ => 1) :=
  Frame.realizes_of_equiv _ _ _ _ (fun _ => one_pos)
    (fun i => (B.high i).trans (one_smul ℝ _).symm)

theorem lo_chart : Frame.Realizes B.e.toLinearMap B.model.lo y (fun _ => μ) :=
  Frame.realizes_of_equiv _ _ _ _ (fun _ => B.pos) B.low

theorem positive :
    PositiveOn B.e.toLinearMap (range B.model.hi ∪ range B.model.lo) := by
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · rw [B.hi_chart.denominators]; exact one_pos
  · rw [B.lo_chart.denominators]; exact B.pos

theorem image : F B.e.toLinearMap '' (Reflection.flat '' Reflection.solid B.model.supports) =
    hull x y := by
  rw [B.model.solid_hull,Projection.image_convexHull B.positive,image_union,
    ← range_comp,← range_comp,show F B.e.toLinearMap ∘ B.model.hi = x from
      funext B.hi_chart.vertices,show F B.e.toLinearMap ∘ B.model.lo = y from
      funext B.lo_chart.vertices]
  rfl

#print axioms e
#print axioms rational_e
#print axioms realizes
#print axioms high
#print axioms low
#print axioms hi_chart
#print axioms lo_chart
#print axioms positive
#print axioms image
end ColumnData
#print axioms hull_eq
end
end PolyHex.MirrorBand
