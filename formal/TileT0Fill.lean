import TilePack
import TileT0Pairs
import TileT0Faces
import TileTetShapes

/-! Exact cover of the reference remainder T0, keeping 25 tetrahedra. -/
namespace PolyHex.TileCert.T0
open Set Cubical Prescribed

theorem positive : 0 < k := by decide

theorem full_mesh : Mesh (rest ++ temp) k := mesh positive pairs full_cert.good

theorem full_hull : support (rest ++ temp) k = hull parent k :=
  full_cert.cover positive (List.cons_ne_nil _ _) full_mesh

theorem full_eq : support (rest ++ temp) k = Tet TetPassage.v := full_hull.trans parent_eq

theorem temp_eq : support temp k = TetPassage.solid false := by
  exact (cone0_cert.cover positive (List.cons_ne_nil _ _) full_mesh.right).trans band_eq

theorem remainder_eq : closure (interior (Tet TetPassage.v) \ TetPassage.solid false) = support rest k :=
  (crop full_mesh pairs full_eq temp_eq).2

noncomputable def filling : TetCover 25 (closure (interior (Tet TetPassage.v) \ TetPassage.solid false)) :=
  retain full_mesh pairs full_eq temp_eq

#print axioms full_mesh
#print axioms full_hull
#print axioms full_eq
#print axioms temp_eq
#print axioms remainder_eq
#print axioms filling
end PolyHex.TileCert.T0
