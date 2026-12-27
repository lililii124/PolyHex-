import WeightedHalfSplit40

/-!
# The common fan in a two-plus-two split

The two three-piece branches share the triangle P A₀ A₁. The coefficient
of the opposite vertex in the face center vanishes. The same ordered
weighted fan therefore covers the whole closed intersection on both sides.
-/
namespace PolyHex.LocalSplit
open Set StellarMap
open Prescribed (HexFilling Tri)
open Cubical (X)
noncomputable section

variable {v : Tet} {a b : Coeff}

theorem oldFace_three (v : Tet) : oldFace v 3 = Tri ![v 0,v 1,v 2] := by
  rw [oldFace,branch_tri]
  have e : ({3}ᶜ : Set (Fin 4)) = {0,1,2} := by
    ext i
    simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff]
    revert i
    decide
  rw [e,image_insert_eq,image_insert_eq,image_singleton]

theorem face_fan_cover (hv : AffineIndependent ℝ v) (hb : FaceCenter b) :
    (⋃ i, Tri ![evaluate v b,v (major i 0).castSucc,v (major i 1).castSucc]) =
      oldFace v 3 := by
  have row (i) : Tri ![evaluate v b,v (major i 0).castSucc,v (major i 1).castSucc] =
      hull (three.tet v b i) ∩ oldFace v 3 := by rw [tri_rotate,fan_triangle hv hb]
  simp_rw [row]
  rw [← iUnion_inter,three.covers v hb.simplex (drop_active hb)]
  exact inter_eq_self_of_subset_right (convexHull_mono (image_subset_range _ _))

theorem FanSkin.common {K B : Set X} {I J : Type} {L : HexFilling K I} {N : HexFilling B J}
    {e w} (hv : AffineIndependent ℝ v) (hb : FaceCenter b)
    (l : FanSkin L (fun i => v i.castSucc) (evaluate v b) e w)
    (r : FanSkin N (fun i => v i.castSucc) (evaluate v b) e w) :
    Common L N (oldFace v 3) :=
  Common.union (face_fan_cover hv hb) (fun i => Common.carried (l i) (r i))

theorem cut22_triangle (hv : AffineIndependent ℝ v) (ha : Inside a)
    (i j k l : Fin 4) (ne : i ≠ j) (x : k ≠ two.drop i) (y : l ≠ two.drop i)
    (rem : ∀ t, t ≠ two.drop j ↔ t = two.drop i ∨ t = k ∨ t = l) :
    hull (two.tet v a i) ∩ hull (two.tet v a j) =
      convexHull ℝ {evaluate v a,v k,v l} := by
  rw [two.shared hv ha.simplex (active22 ha) ne,oldFace]
  have eq : ({two.drop j}ᶜ : Set (Fin 4)) = {two.drop i,k,l} := by
    ext t
    exact rem t
  rw [eq,image_insert_eq,image_insert_eq,image_singleton]
  simp only [replaced,if_true,if_neg x,if_neg y]

theorem cut22_shared (hv : AffineIndependent ℝ v) (ha : Inside a) :
    hull (two.tet v a 2) ∩ hull (two.tet v a 3) = oldFace (two.tet v a 2) 3 := by
  rw [cut22_triangle hv ha 2 3 0 1 (by decide) (by decide) (by decide) (by decide),
    oldFace_three,branch_tri]
  rfl

#print axioms oldFace_three
#print axioms face_fan_cover
#print axioms FanSkin.common
#print axioms cut22_triangle
#print axioms cut22_shared
end
end PolyHex.LocalSplit
