import MirrorBandAllocation
import MappedRest

/-!
# Transport of the lateral triangulation and its weights

At an upper vertex the reference weight is the inverse of its
denominator. Reflection preserves this reference weight. Thus the
lower vertex acquires exactly the column factor, and a vertex in the
reflection plane keeps weight one.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Rational (Scalar Coords RationalMap)
open RealWeights (Positive lift)
open Projection (H PositiveOn F D)
open Reflection (flat solid)
noncomputable section

def slotSite (k : Tile) : Fin 3 → Site := ![source k,first k,last k]

theorem weights_slot (w : Site → ℝ) (k : Tile) (j : Fin 3) :
    weights w k j = w (slotSite k j) := by fin_cases j <;> rfl

theorem edge_columns (i) : TileCert.edgeColumns i = (even i,odd i) := by
  fin_cases i <;> rfl

namespace Model
variable (P : Model)

def loc (b : Bool) (p : Site) := if p.1 then P.endLayer b p.2 else mid p.2

theorem loc_mem (b p) : P.loc b p ∈ flat '' solid P.supports := by
  rcases p with ⟨_|_,i⟩
  · exact P.mid_mem i
  · cases b
    · exact P.hi_mem i
    · exact P.lo_mem i

theorem lateral_loc (b k j) : P.lateral b k j = P.loc b (slotSite k j) := by
  rcases k with ⟨i,t⟩
  cases t <;> fin_cases j <;> rfl

#print axioms loc_mem
#print axioms lateral_loc
end Model

namespace Frustum
variable (B : Frustum)

def loc (b : Bool) (p : Site) :=
  if p.1 then (if b then B.y else B.x) p.2 else B.m p.2

def pull (p : Site) := (D B.e.toLinearMap (B.model.loc false p))⁻¹

theorem pull_pos (p) : 0 < B.pull p := inv_pos.mpr (B.epos (B.model.loc_mem false p))

theorem pull_rat (r : B.Rational) (p) : Scalar (B.pull p) := by
  have h : RationalPoint (B.model.loc false p) := by
    rcases p with ⟨_|_,i⟩
    · exact mid_rat i
    · exact r.1.hi i
  simpa only [one_div] using Scalar.one.div (PolyHex.Rational.projective r.2 h).1

theorem side_loc (b k j) : B.side b k.1 k.2 j = B.loc b (slotSite k j) := by
  rcases k with ⟨i,t⟩
  change B.side b i t j = _
  rw [side,TileCert.sideTriple,edge_columns]
  cases t <;> fin_cases j <;> rfl

theorem loc_map (b p) : F B.e.toLinearMap (B.model.loc b p) = B.loc b p := by
  rcases p with ⟨_|_,i⟩
  · exact B.map_mid i
  · cases b
    · exact B.hi_chart.vertices i
    · exact B.lo_chart.vertices i

theorem loc_mem (b p) : B.loc b p ∈ hull B.x B.y := by
  rw [← B.onto,← B.loc_map]
  exact mem_image_of_mem _ (B.model.loc_mem b p)

theorem side_mem (b i cut) (j) : B.side b i cut j ∈ hull B.x B.y := by
  rw [B.side_loc b (i,cut)]
  exact B.loc_mem _ _

theorem side_sub (b i cut) : Tri (B.side b i cut) ⊆ hull B.x B.y :=
  convexHull_min (range_subset_iff.mpr (B.side_mem b i cut)) (convex_convexHull ℝ _)

theorem weight_loc (b p) :
    B.pull p * D B.e.toLinearMap (B.model.loc b p) = (B.alloc (B.loc b p)).val := by
  rcases p with ⟨_|_,i⟩
  · change (D B.e.toLinearMap (mid i))⁻¹ * D B.e.toLinearMap (mid i) = (B.alloc (B.m i)).val
    rw [inv_mul_cancel₀ (B.epos (B.model.mid_mem i)).ne',B.alloc_m]
  · cases b
    · change (D B.e.toLinearMap (B.model.hi i))⁻¹ *
        D B.e.toLinearMap (B.model.hi i) = (B.alloc (B.x i)).val
      rw [B.hi_chart.denominators,inv_mul_cancel₀ (B.dpos i).ne',B.alloc_x]
    · change (D B.e.toLinearMap (B.model.hi i))⁻¹ *
        D B.e.toLinearMap (B.model.lo i) = (B.alloc (B.y i)).val
      rw [B.hi_chart.denominators,B.lo_chart.denominators,← mul_assoc,
        inv_mul_cancel₀ (B.dpos i).ne',one_mul,B.alloc_y]

theorem denominator_pos (b k j) : 0 < D B.e.toLinearMap (B.model.lateral b k j) := by
  rw [B.model.lateral_loc]
  exact B.epos (B.model.loc_mem _ _)

theorem map_lateral (b k j) :
    F B.e.toLinearMap (B.model.lateral b k j) = B.side b k.1 k.2 j := by
  rw [B.model.lateral_loc,B.loc_map,B.side_loc]

theorem side_indep (b i cut) : AffineIndependent ℝ (B.side b i cut) := by
  have h : F B.e.toLinearMap ∘ B.model.lateral b (i,cut) = B.side b i cut :=
    funext (B.map_lateral b (i,cut))
  rw [← h]
  exact Projection.image_affineIndependent B.e
    (fun _ ⟨j,e⟩ => e ▸ B.denominator_pos b (i,cut) j)
      (B.model.lateral_independent b (i,cut))

theorem weight_lateral (b k j) :
    weights B.pull k j * D B.e.toLinearMap (B.model.lateral b k j) =
      1 * (B.alloc (B.side b k.1 k.2 j)).val := by
  rw [one_mul,weights_slot,B.model.lateral_loc,B.side_loc,B.weight_loc]

theorem filling :
    ∃ L : HexFilling (hull B.x B.y) (Fin 332),
      (∀ b, L.HasFacet (B.cap b)) ∧
      (∀ b i cut, WeightedTriangle.Carried L (B.side b i cut)
        (fun j => (B.alloc (B.side b i cut j)).val)) ∧
      (B.Rational → L.Rational) := by
  obtain ⟨L,_,caps,sides,rat⟩ := B.model.filling B.pull_pos
  refine ⟨L.map B.e B.epos B.onto,fun b => ?_,fun b i cut => ?_,fun r => ?_⟩
  · rw [← B.map_cap]
    exact L.map_facet _ _ _ (caps b)
  · obtain ⟨hu,ha,carried⟩ := sides b (i,cut)
    exact WeightedTriangle.carry_image hu ha (B.denominator_pos b (i,cut))
      (B.map_lateral b (i,cut)) (one_pos : (0:ℝ) < 1) (B.weight_lateral b (i,cut))
      _ (fun k => L.map_facet B.e B.epos B.onto (carried k))
      (B.side_indep b i cut) (fun j => (B.alloc (B.side b i cut j)).property)
  · exact L.map_rat _ _ _ (rat r.1 (B.pull_rat r)) r.2

#print axioms pull_pos
#print axioms pull_rat
#print axioms side_loc
#print axioms loc_map
#print axioms loc_mem
#print axioms side_mem
#print axioms side_sub
#print axioms weight_loc
#print axioms denominator_pos
#print axioms map_lateral
#print axioms side_indep
#print axioms weight_lateral
#print axioms filling
end Frustum

#print axioms weights_slot
#print axioms edge_columns
end
end PolyHex.MirrorBand
