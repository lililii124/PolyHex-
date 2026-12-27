import TileBoundary
import TilePack
import MappedSkin

/-! A retained list and its exact boundary triangles in the same indexing. -/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

theorem retain_skin {pts : List Point} {ts cs : List Block} {k : ℤ} {P U : Set X}
    {D : List (List Point)} (hk : 0 < k) (m : Mesh (ts ++ cs) k)
    (pairs : Pairs (ts ++ cs)) (cover : support (ts ++ cs) k = P)
    (tmp : support cs k = U) (shape : hull pts k = P)
    (exposed : Exposed pts ts cs D) (linked : Linked ts D ts) :
    (retain m pairs cover tmp).HasSkin (traces D k) := by
  have full := cover.trans shape.symm
  have eq := (crop m pairs cover tmp).2
  constructor
  · rw [eq]
    exact boundary_eq hk m pairs full exposed linked
  · rintro _ ⟨tri,htri,rfl⟩
    obtain ⟨a,mem,i,f⟩ := ((exposed tri htri).sound hk m pairs full).2
    dsimp only
    rw [f]
    exact number_facet m.left pairs.nodup.of_append_left eq mem i

#print axioms retain_skin
end PolyHex.TileCert
