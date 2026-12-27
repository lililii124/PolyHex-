import MirrorBandTransfer

/-!
# Identifying a chart with a recorded solid hexahedron

The cap vertices are kept in the order used by the two reference
stacks. The face equations record the order of the other facets as well.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Rational (Scalar Coords RationalMap)
open RealWeights (Positive lift)
open Projection (H PositiveOn F D)
open Reflection (flat solid)
noncomputable section

namespace Frustum
structure Fits (B : Frustum) (G : SolidHex) : Prop where
  x : B.x = (G.face 4).v
  y : B.y = (G.face 5).v
  body : hull B.x B.y = G.cell.body
  faces : ∀ f, (G.face f).body = HexSupport.sideBody (HexSupport.stack B.x B.y) f

namespace Fits
variable {B : Frustum} {G : SolidHex} (h : B.Fits G)
include h

theorem first : B.cap false = (G.face 4).body := by
  rw [h.faces,HexSupport.stack_base]
  rfl

theorem last : B.cap true = (G.face 5).body := by
  rw [h.faces,HexSupport.stack_top]
  rfl

theorem filling :
    ∃ L : HexFilling G.cell.body (Fin 332),
      (L.HasFacet (G.face 4).body ∧ L.HasFacet (G.face 5).body) ∧
      (∀ b i cut, WeightedTriangle.Carried L (B.side b i cut)
        (fun j => (B.alloc (B.side b i cut j)).val)) ∧
      (B.Rational → L.Rational) := by
  rw [← h.body,← h.first,← h.last]
  obtain ⟨L,caps,sides,r⟩ := B.filling
  exact ⟨L,⟨caps false,caps true⟩,sides,r⟩

#print axioms first
#print axioms last
#print axioms filling
end Fits
#print axioms Fits
end Frustum

namespace ColumnData
open HexSupport
variable {x y : Row} {μ : ℝ} (B : ColumnData x y μ)

theorem place_fits (A : H ≃ₗ[ℝ] H) (hp : PositiveOn A.toLinearMap (hull x y))
    (P : Planes (stack x y)) (pos : PositiveOn A.toLinearMap P.certified.cell.body) :
    (B.place A hp).Fits (P.certified.map A pos) := by
  constructor
  · funext i
    fin_cases i <;> rfl
  · funext i
    fin_cases i <;> rfl
  · rw [B.place_body,SolidHex.map_body,P.certified_body,hull_eq]
  · intro f
    rw [SolidHex.map_face,P.certified_face,sideBody,sideBody]
    have ph : PositiveOn A.toLinearMap (range (stack x y ∘ CubeExample.cycle f)) := by
      rintro _ ⟨j,rfl⟩
      exact pos (subset_convexHull ℝ _ (mem_range_self (CubeExample.cycle f j)))
    rw [Projection.image_convexHull ph,← range_comp]
    apply congrArg (fun v : Fin 4 → X => convexHull ℝ (range v))
    funext i
    simp only [Function.comp_apply,stack]
    split <;> rfl

#print axioms place_fits
end ColumnData
end
end PolyHex.MirrorBand
