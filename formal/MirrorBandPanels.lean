import MirrorBandFits
import RadialSolid

/-!
# Four closed triangles on each full lateral facet

The upper and lower half-bands have precisely the same four horizontal
supporting lines. Restricting their union to one such supporting
plane gives the complete facet, including all edges of the cut.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Rational (Scalar Coords RationalMap)
open RealWeights (Positive lift)
open Projection (H PositiveOn F D)
open Reflection (flat solid)
noncomputable section

open Reflection (flatFlip upper)
open HexSupport (sideBody stack)

theorem side_special (i : Fin 4) : side i = Radial.lateral i := rfl

theorem reverse_facet (x y : Row) (i) :
    sideBody (stack x y) (side i) = sideBody (stack y x) (side i) := by
  rw [side_special,Radial.stack_lateral,Radial.stack_lateral,union_comm]

#print axioms side_special
#print axioms reverse_facet
namespace Model
variable (P : Model)

theorem upper_cut (i) : (P.panel i).body =
    (flat '' upper P.supports) ∩ {x | P.cuts false (side i) x = P.level false (side i)} := by
  rw [← P.half_body]
  exact (P.planes false).side_eq _

theorem full_cut (i) : sideBody (stack P.lo P.hi) (side i) =
    (flat '' solid P.supports) ∩ {x | P.cuts false (side i) x = P.level false (side i)} := by
  have vertices : P.vertex true = stack P.lo P.hi := funext (P.vertex_eq true)
  have face : sideBody (P.vertex true) (side i) = P.band.cell.body ∩
      {x | P.cuts true (side i) x = P.level true (side i)} :=
    (P.planes true).side_eq _
  rw [vertices,P.band_body] at face
  rw [face]
  fin_cases i <;> rfl

theorem paired_panel (i) :
    sideBody (stack P.lo P.hi) (side i) =
      (P.panel i).body ∪ flatFlip '' (P.panel i).body := by
  rw [P.full_cut,P.upper_cut,Reflection.halves,image_union,
    ← Reflection.flatFlip_image,union_inter_distrib_right]
  have eq (x) : P.cuts false (side i) (flatFlip x) = P.cuts false (side i) x := by
    fin_cases i <;> rfl
  congr 1
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x,⟨hx,(eq x).symm.trans h⟩,rfl⟩
  · rintro ⟨x,⟨hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(eq x).trans h⟩

theorem triangle_reflection (k) :
    flatFlip '' P.triangle k = Tri (P.lateral true k) := by
  change flatFlip.toLinearMap '' convexHull ℝ (range (P.triple k)) = _
  rw [LinearMap.image_convexHull,← range_comp,P.lateral_bottom]
  rfl

theorem four_triangles (i) :
    sideBody (stack P.lo P.hi) (side i) =
      ⋃ b, ⋃ t, Tri (P.lateral b (i,t)) := by
  have two (T : Bool → Set X) : (⋃ b, T b) = T false ∪ T true := by
    ext x
    simp only [mem_iUnion,mem_union]
    constructor
    · rintro ⟨_|_,h⟩
      · exact Or.inl h
      · exact Or.inr h
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
  rw [P.paired_panel,← P.panel_cover,image_union,
    P.triangle_reflection,P.triangle_reflection,two,two,two]
  rfl

#print axioms upper_cut
#print axioms full_cut
#print axioms paired_panel
#print axioms triangle_reflection
#print axioms four_triangles
end Model

namespace Frustum
variable (B : Frustum)

theorem lateral_image (b k) :
    F B.e.toLinearMap '' Tri (B.model.lateral b k) = Tri (B.side b k.1 k.2) := by
  have h : PositiveOn B.e.toLinearMap (range (B.model.lateral b k)) := by
    rintro _ ⟨j,rfl⟩
    exact B.denominator_pos b k j
  have m : F B.e.toLinearMap ∘ B.model.lateral b k = B.side b k.1 k.2 :=
    funext (B.map_lateral b k)
  rw [Tri,Projection.image_convexHull h,← range_comp,m]
  rfl

theorem stack_image (f) : F B.e.toLinearMap '' sideBody (stack B.model.lo B.model.hi) f =
    sideBody (stack B.y B.x) f := by
  have h : PositiveOn B.e.toLinearMap (range (stack B.model.lo B.model.hi ∘ CubeExample.cycle f)) := by
    rintro _ ⟨j,rfl⟩
    simp only [Function.comp_apply,stack]
    split
    · exact B.positive (Or.inl (mem_range_self _))
    · exact B.positive (Or.inr (mem_range_self _))
  rw [sideBody,sideBody,Projection.image_convexHull h,← range_comp]
  apply congrArg (fun v : Fin 4 → X => convexHull ℝ (range v))
  funext i
  simp only [Function.comp_apply,stack]
  split
  · exact B.hi_chart.vertices _
  · exact B.lo_chart.vertices _

theorem four_triangles (i) :
    sideBody (stack B.x B.y) (MirrorBand.side i) =
      ⋃ b, ⋃ t, Tri (B.side b i t) := by
  rw [reverse_facet,← B.stack_image,B.model.four_triangles]
  simp only [image_iUnion,B.lateral_image]

theorem Fits.facet {B : Frustum} {G : SolidHex} (h : B.Fits G) (i) :
    (G.face (MirrorBand.side i)).body = ⋃ b, ⋃ t, Tri (B.side b i t) := by
  rw [h.faces,B.four_triangles]

#print axioms lateral_image
#print axioms stack_image
#print axioms four_triangles
#print axioms Fits.facet
end Frustum
end
end PolyHex.MirrorBand
