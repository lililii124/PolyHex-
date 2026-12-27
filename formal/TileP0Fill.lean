import TilePack
import TileP0Pairs
import TileP0Faces
import TilePyrShapes

/-! Exact cover of the reference remainder P0, keeping 102 tetrahedra. -/
namespace PolyHex.TileCert.P0
open Set Cubical Prescribed

theorem positive : 0 < k := by decide

theorem full_mesh : Mesh (rest ++ temp) k := mesh positive pairs full_cert.good

theorem full_hull : support (rest ++ temp) k = hull parent k :=
  full_cert.cover positive (List.cons_ne_nil _ _) full_mesh

theorem full_eq : support (rest ++ temp) k = Turns.roof := full_hull.trans parent_eq

theorem temp_eq : support temp k = (⋃ i, Turns.band false i) := by
  have m : Mesh (((cone0 ++ cone1) ++ cone2) ++ cone3) k := full_mesh.right
  rw [temp,support_append,support_append,support_append,
    cone0_cert.cover positive (List.cons_ne_nil _ _) m.left.left.left,
    cone1_cert.cover positive (List.cons_ne_nil _ _) m.left.left.right,
    cone2_cert.cover positive (List.cons_ne_nil _ _) m.left.right,
    cone3_cert.cover positive (List.cons_ne_nil _ _) m.right,band_eq]

theorem remainder_eq : closure (interior (Turns.roof) \ (⋃ i, Turns.band false i)) = support rest k :=
  (crop full_mesh pairs full_eq temp_eq).2

noncomputable def filling : TetCover 102 (closure (interior (Turns.roof) \ (⋃ i, Turns.band false i))) :=
  retain full_mesh pairs full_eq temp_eq

#print axioms full_mesh
#print axioms full_hull
#print axioms full_eq
#print axioms temp_eq
#print axioms remainder_eq
#print axioms filling
end PolyHex.TileCert.P0
