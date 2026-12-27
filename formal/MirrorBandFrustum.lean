import MirrorBandChart
import MirrorBandFill
import TileSides

/-!
# Physical frusta

Compose the column chart and an arbitrary admissible parent chart.  The
relative denominator of each column need not be constant after placement.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Rational (Scalar Coords RationalMap)
open RealWeights (Positive lift)
open Projection (H PositiveOn F D)
open Reflection (flat solid)
noncomputable section

structure Frustum where
  model : Model
  e : H ≃ₗ[ℝ] H
  x : Row
  y : Row
  μ : Fin 4 → ℝ
  d : Fin 4 → ℝ
  pos : ∀ i, 0 < μ i
  dpos : ∀ i, 0 < d i
  high : ∀ i, e (lift (model.hi i)) = d i • lift (x i)
  low : ∀ i, e (lift (model.lo i)) = (d i * μ i) • lift (y i)

namespace Frustum
variable (B : Frustum)

def Rational : Prop := B.model.Rational ∧ RationalMap B.e.toLinearMap

def m : Row := fun j => TileCert.columnPoint (B.x j) (B.y j) (B.μ j)

def side (b : Bool) (i : Fin 4) (cut : Bool) : Fin 3 → X :=
  TileCert.sideTriple (if b then B.y else B.x) B.m i cut

def cap (b : Bool) := convexHull ℝ (range (if b then B.y else B.x))

theorem hi_chart : Frame.Realizes B.e.toLinearMap B.model.hi B.x B.d :=
  Frame.realizes_of_equiv _ _ _ _ B.dpos B.high

theorem lo_chart : Frame.Realizes B.e.toLinearMap B.model.lo B.y (fun i => B.d i * B.μ i) :=
  Frame.realizes_of_equiv _ _ _ _ (fun i => mul_pos (B.dpos i) (B.pos i)) B.low

theorem positive :
    PositiveOn B.e.toLinearMap (range B.model.hi ∪ range B.model.lo) := by
  rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
  · rw [B.hi_chart.denominators]; exact B.dpos i
  · rw [B.lo_chart.denominators]; exact mul_pos (B.dpos i) (B.pos i)

theorem epos : PositiveOn B.e.toLinearMap (flat '' solid B.model.supports) := by
  rw [B.model.solid_hull]
  exact Projection.positive_convexHull B.positive

theorem onto : F B.e.toLinearMap '' (flat '' solid B.model.supports) = hull B.x B.y := by
  rw [B.model.solid_hull,Projection.image_convexHull B.positive,image_union,
    ← range_comp,← range_comp,show F B.e.toLinearMap ∘ B.model.hi = B.x from
      funext B.hi_chart.vertices,show F B.e.toLinearMap ∘ B.model.lo = B.y from
      funext B.lo_chart.vertices]
  rfl

theorem map_cap (b) : F B.e.toLinearMap '' B.model.endBody b = B.cap b := by
  cases b
  · exact B.hi_chart.hull
  · exact B.lo_chart.hull

theorem m_between (i) : B.m i ∈ openSegment ℝ (B.x i) (B.y i) :=
  TileCert.columnPoint_mem _ _ (B.pos i)

private theorem simplified {d u : ℝ} (hd : 0 < d) (hu : 0 < u) :
    (1/2 * d / (1/2 * d + 1/2 * (d*u)) = (1+u)⁻¹) ∧
    (1/2 * (d*u) / (1/2 * d + 1/2 * (d*u)) = (1+u)⁻¹ * u) := by
  have ht : 0 < 1/2 * d + 1/2 * (d*u) := by positivity
  have hv : 0 < 1+u := by positivity
  constructor <;> field_simp <;> ring

theorem map_mid (i) : F B.e.toLinearMap (mid i) = B.m i := by
  have h : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hi := B.positive (Or.inl (mem_range_self i))
  have lo := B.positive (Or.inr (mem_range_self i))
  have s := simplified (B.dpos i) (B.pos i)
  rw [← B.model.mid_mean,Projection.image_mix hi lo h,B.hi_chart.denominators,
    B.lo_chart.denominators,B.hi_chart.vertices,B.lo_chart.vertices,
    s.1,s.2,m,TileCert.columnPoint,smul_add,smul_smul]

theorem d_rat (r : B.Rational) (i) : Scalar (B.d i) := by
  rw [← B.hi_chart.denominators]
  exact (PolyHex.Rational.projective r.2 (r.1.hi i)).1

theorem μ_rat (r : B.Rational) (i) : Scalar (B.μ i) := by
  have q : Scalar (B.d i * B.μ i) := by
    rw [← B.lo_chart.denominators i]
    exact (PolyHex.Rational.projective r.2 (r.1.lo i)).1
  simpa only [mul_div_cancel_left₀ _ (B.dpos i).ne'] using q.div (B.d_rat r i)

theorem m_rat (r : B.Rational) (i) : RationalPoint (B.m i) := by
  rw [← B.map_mid]
  exact (PolyHex.Rational.projective r.2 (mid_rat i)).2

#print axioms hi_chart
#print axioms lo_chart
#print axioms positive
#print axioms epos
#print axioms onto
#print axioms map_cap
#print axioms m_between
#print axioms simplified
#print axioms map_mid
#print axioms d_rat
#print axioms μ_rat
#print axioms m_rat
end Frustum

theorem x_mem_hull (x y : Row) (i) : x i ∈ hull x y :=
  subset_convexHull ℝ _ (Or.inl (mem_range_self i))

theorem y_mem_hull (x y : Row) (i) : y i ∈ hull x y :=
  subset_convexHull ℝ _ (Or.inr (mem_range_self i))

#print axioms x_mem_hull
#print axioms y_mem_hull

namespace ColumnData
variable {x y : Row} {μ : ℝ} (B : ColumnData x y μ)
variable (A : H ≃ₗ[ℝ] H) (hp : PositiveOn A.toLinearMap (hull x y))

def place : Frustum where
  model := B.model
  e := B.e.trans A
  x := F A.toLinearMap ∘ x
  y := F A.toLinearMap ∘ y
  μ i := μ * D A.toLinearMap (y i) / D A.toLinearMap (x i)
  d i := D A.toLinearMap (x i)
  pos i := div_pos (mul_pos B.pos (hp (y_mem_hull x y i))) (hp (x_mem_hull x y i))
  dpos i := hp (x_mem_hull x y i)
  high i := by
    rw [LinearEquiv.trans_apply,B.high]
    exact RealWeights.vertex_image _ (hp (x_mem_hull x y i)) rfl
  low i := by
    rw [LinearEquiv.trans_apply,B.low,map_smul,
      mul_div_cancel₀ _ (hp (x_mem_hull x y i)).ne']
    change μ • A.toLinearMap (lift (y i)) = _
    rw [RealWeights.vertex_image _ (hp (y_mem_hull x y i)) rfl,smul_smul]
    rfl

theorem place_body : hull (B.place A hp).x (B.place A hp).y =
    F A.toLinearMap '' hull x y := by
  have h : PositiveOn A.toLinearMap (range x ∪ range y) :=
    fun _ h => hp (subset_convexHull ℝ _ h)
  rw [hull,hull,Projection.image_convexHull h,image_union,← range_comp,← range_comp]
  rfl

theorem place_rat (ha : RationalMap A.toLinearMap) : (B.place A hp).Rational :=
  ⟨B.rational,PolyHex.Rational.compose ha B.rational_e⟩

#print axioms place
#print axioms place_body
#print axioms place_rat
end ColumnData
end
end PolyHex.MirrorBand
