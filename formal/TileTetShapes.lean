import TileT0Data
import TileT1Data
import TileSeal
import TetPassage

/-!
# Integer realizations of both tetrahedral passages

The two templates use different denominators. In each case the first
four rows give the vertices of the reference tetrahedron. The two
ordered groups of four aperture points generate the passage solid.
-/
namespace PolyHex.TileCert
open Set Prescribed TetPassage
open Turns (Point)

private theorem hull_four (a b c d : Point) (k : ℤ) :
    hull [a,b,c,d] k = convexHull ℝ (range ((⟨a,b,c,d⟩ : Block).real k)) := by
  apply congrArg (convexHull ℝ)
  ext x
  simp [mem_range, Fin.exists_fin_succ, Block.real, or_and_right, exists_or,
    eq_comm, or_comm, or_left_comm, or_assoc]

private theorem hull_append (l r : List Point) (k : ℤ) :
    hull (l ++ r) k = convexHull ℝ (hull l k ∪ hull r k) := by
  unfold hull
  rw [convexHull_convexHull_union_left, convexHull_convexHull_union_right, ← image_union]
  have split : {x | x ∈ l ++ r} = {x | x ∈ l} ∪ {x | x ∈ r} := by
    ext x
    exact List.mem_append
  rw [split]

namespace T0

theorem parent_eq : hull parent k = Tet TetPassage.v := by
  rw [parent, hull_four, Tet]
  apply congrArg (convexHull ℝ)
  apply congrArg range
  funext j i
  fin_cases j <;> fin_cases i <;> norm_num
    [Block.real, p0, p1, p2, p3, k, Point.real, v, Frame.referenceTetra]

private theorem in_eq : (⟨p4,p5,p6,p7⟩ : Block).real k = Aperture.corner (entry false) := by
  funext j i
  fin_cases j <;> fin_cases i <;>
    norm_num [Block.real, p4, p5, p6, p7, k, Point.real, Aperture.corner,
      StellarMap.evaluate_apply, Fin.sum_univ_three, Aperture.coeff, entry,
      v, Frame.referenceTetra]

private theorem out_eq : (⟨p8,p9,p10,p11⟩ : Block).real k = Aperture.corner (exit false) := by
  funext j i
  fin_cases j <;> fin_cases i <;>
    norm_num [Block.real, p8, p9, p10, p11, k, Point.real, Aperture.corner,
      StellarMap.evaluate_apply, Fin.sum_univ_three, Aperture.coeff, exit,
      v, Frame.referenceTetra]

theorem band_eq : hull band0 k = TetPassage.solid false := by
  change hull ([p4,p5,p6,p7] ++ [p8,p9,p10,p11]) k = _
  rw [hull_append, hull_four, hull_four, in_eq, out_eq]
  rfl

#print axioms parent_eq
#print axioms band_eq
end T0

namespace T1

theorem parent_eq : hull parent k = Tet TetPassage.v := by
  rw [parent, hull_four, Tet]
  apply congrArg (convexHull ℝ)
  apply congrArg range
  funext j i
  fin_cases j <;> fin_cases i <;> norm_num
    [Block.real, p0, p1, p2, p3, k, Point.real, v, Frame.referenceTetra]

private theorem in_eq : (⟨p4,p5,p6,p7⟩ : Block).real k = Aperture.corner (entry true) := by
  funext j i
  fin_cases j <;> fin_cases i <;>
    norm_num [Block.real, p4, p5, p6, p7, k, Point.real, Aperture.corner,
      StellarMap.evaluate_apply, Fin.sum_univ_three, Aperture.coeff, entry,
      v, Frame.referenceTetra] <;> rfl

private theorem out_eq : (⟨p8,p9,p10,p11⟩ : Block).real k = Aperture.corner (exit true) := by
  funext j i
  fin_cases j <;> fin_cases i <;>
    norm_num [Block.real, p8, p9, p10, p11, k, Point.real, Aperture.corner,
      StellarMap.evaluate_apply, Fin.sum_univ_three, Aperture.coeff, exit,
      v, Frame.referenceTetra] <;> rfl

theorem band_eq : hull band0 k = TetPassage.solid true := by
  change hull ([p4,p5,p6,p7] ++ [p8,p9,p10,p11]) k = _
  rw [hull_append, hull_four, hull_four, in_eq, out_eq]
  rfl

#print axioms parent_eq
#print axioms band_eq
end T1

end PolyHex.TileCert
