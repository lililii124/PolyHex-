import RadialLayers
import LayerHull

/-!
# The two reflection cells realize the prescribed sweeps
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed
noncomputable section

variable {ι : Type*} (P : Supports ι) (g : Quad) (i : ι)
  (face : ∀ v ∈ flat.symm '' g.body, P.n i v.1 + P.a i * v.2 = P.c i)
  (up : ∀ v ∈ flat.symm '' g.body, 0 ≤ v.2)

theorem flat_radial_patch : flat '' (flat.symm '' g.body) = g.body := by
  simp [image_image]

theorem solidA_body :
    (solidA P g i face).cell.body = flat '' layerA P (flat.symm '' g.body) := by
  rw [solidA_hull,layerA_hull P (radial_convex g),flat_convexHull,image_union,flat_radial_patch]

theorem solidB_body :
    (solidB P g i face up).cell.body = flat '' layerB P (flat.symm '' g.body) := by
  rw [solidB_hull,layerB_hull P (radial_convex g) up,flat_convexHull,image_union]

theorem solid_middle :
    ((solidA P g i face).face 5).body = ((solidB P g i face up).face 4).body :=
  (solidA_top P g i face).trans (solidB_bottom P g i face up).symm

#print axioms flat_radial_patch
#print axioms solidA_body
#print axioms solidB_body
#print axioms solid_middle

end
end PolyHex.Reflection
