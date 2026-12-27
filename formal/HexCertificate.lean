import HexLattice
import HexDiagonal
import SolidHex

/-!
# From six supporting planes to a full convex hexahedron

The certificate recovers all facets and edges from equalities and
strict inequalities on eight labelled points in real three-space.
The two distinguished quadrangles in a stack have indices 4 and 5.
-/
namespace PolyHex.HexSupport
open Cubical Set Prescribed CubeExample

namespace Planes
variable {p : Corner → X} (P : Planes p)

def quad (f : Fin 6) : Quad where
  v := p ∘ cycle f
  inj := P.inj.comp (cycle_injective f)
  diagonals := P.diagonals f
  corners := fun j => isExtreme_singleton.mp
    ((isExtreme_singleton.mpr (P.extreme_vertex (cycle f j))).mono
      (P.side_extreme f).1 (singleton_subset_iff.mpr (side_mem p f j)))
  sides := fun j => ((P.edge_iff _ _).mp (cycle_adj f j)).2.mono (P.side_extreme f).1
    ((side_convex p f).segment_subset (side_mem p f j) (side_mem p f (j+1)))

def certified : SolidHex where
  cell := P.cell
  full := P.full
  face := P.quad
  distinct := by
    intro f g h
    exact P.side_order (f := f) (g := g) h.subset
  listed := P.facet_iff

theorem certified_body : P.certified.cell.body = body p := rfl
theorem certified_corner (u : Corner) : P.certified.cell.corner u = p u := rfl
theorem certified_face (f : Fin 6) : (P.certified.face f).body = sideBody p f := rfl
theorem certified_vertex (f : Fin 6) (j : Fin 4) :
    (P.certified.face f).v j = p (cycle f j) := rfl

theorem bottom {a b : Fin 4 → X} (H : Planes (stack a b)) :
    (H.certified.face 4).body = convexHull ℝ (range a) := stack_base a b

theorem top {a b : Fin 4 → X} (H : Planes (stack a b)) :
    (H.certified.face 5).body = convexHull ℝ (range b) := stack_top a b

#print axioms quad
#print axioms certified
#print axioms certified_body
#print axioms certified_corner
#print axioms certified_face
#print axioms certified_vertex
#print axioms bottom
#print axioms top
end Planes
end PolyHex.HexSupport
