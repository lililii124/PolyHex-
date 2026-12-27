import MirrorBandTransfer

/-!
# The mapped triangles are exactly the template side triangles

This identifies the column cuts after a second projective change of
coordinates. The positivity assumptions are required only on the
convex hull of the eight reference corners.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Rational (Scalar Coords RationalMap)
open RealWeights (Positive lift)
open Projection (H PositiveOn F D)
open Reflection (flat solid)
noncomputable section

open TileCert (columnPoint sideTriple)
open WeightedTriangle (cut cut_map)

theorem column_cut (x y : X) (μ : ℝ) : columnPoint x y μ = cut x y 1 μ := by
  rw [columnPoint,smul_add,smul_smul,cut,one_div,mul_comm _ μ,← div_eq_mul_inv]

theorem column_image {A : Projection.Hom} {x y : X} {μ : ℝ}
    (hx : 0 < D A x) (hy : 0 < D A y) (hu : 0 < μ) :
    F A (columnPoint x y μ) =
      columnPoint (F A x) (F A y) (μ * D A y / D A x) := by
  rw [column_cut,column_cut]
  exact cut_map hx hy one_pos hu hx (by rw [one_mul,mul_one])
    (mul_div_cancel₀ _ hx.ne').symm

#print axioms column_cut
#print axioms column_image

def col (x y : Row) (μ : ℝ) : Row := fun i => columnPoint (x i) (y i) μ

theorem col_mem (x y : Row) {μ : ℝ} (hu : 0 < μ) (i) : col x y μ i ∈ hull x y :=
  (convex_convexHull ℝ _).openSegment_subset (x_mem_hull x y i)
    (y_mem_hull x y i) (TileCert.columnPoint_mem _ _ hu)

theorem source_mem (x y : Row) {μ : ℝ} (hu : 0 < μ) (b : Bool) (i t j) :
    sideTriple (if b then y else x) (col x y μ) i t j ∈ hull x y := by
  have hz (k : Fin 4) : (if b then y else x) k ∈ hull x y := by
    cases b
    · exact x_mem_hull x y k
    · exact y_mem_hull x y k
  cases t <;> fin_cases j <;> first | exact hz _ | exact col_mem x y hu _

#print axioms col_mem
#print axioms source_mem

namespace ColumnData
variable {x y : Row} {μ : ℝ} (B : ColumnData x y μ)
  (A : H ≃ₗ[ℝ] H) (hp : PositiveOn A.toLinearMap (hull x y))

theorem place_mid (i) : F A.toLinearMap (col x y μ i) = (B.place A hp).m i :=
  column_image (hp (x_mem_hull x y i)) (hp (y_mem_hull x y i)) B.pos

theorem place_side (b : Bool) (i t) :
    F A.toLinearMap ∘ sideTriple (if b then y else x) (col x y μ) i t =
      (B.place A hp).side b i t := by
  funext j
  have hz (k : Fin 4) : F A.toLinearMap ((if b then y else x) k) =
      (if b then (B.place A hp).y else (B.place A hp).x) k := by cases b <;> rfl
  cases t <;> fin_cases j <;> first | exact hz _ | exact B.place_mid A hp _

theorem place_lateral (b i t) :
    Tri ((B.place A hp).side b i t) ∈
      (fun W => F A.toLinearMap '' W) '' TileCert.lateral x y μ := by
  let z := if b then y else x
  have hz : z ∈ ({x,y} : Set Row) := by cases b <;> simp [z]
  let v := sideTriple z (col x y μ) i t
  have hv : PositiveOn A.toLinearMap (range v) := by
    rintro _ ⟨j,rfl⟩
    exact hp (source_mem x y B.pos b i t j)
  refine ⟨Tri v,TileCert.mem_lateral.mpr ⟨z,hz,i,t,rfl⟩,?_⟩
  change F A.toLinearMap '' convexHull ℝ (range v) = _
  rw [Projection.image_convexHull hv,← range_comp,show F A.toLinearMap ∘ v = _ from
    B.place_side A hp b i t]
  rfl

#print axioms place_mid
#print axioms place_side
#print axioms place_lateral
end ColumnData
end
end PolyHex.MirrorBand
