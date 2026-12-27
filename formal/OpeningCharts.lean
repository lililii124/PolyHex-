import OpeningChart
import Aperture

/-!
# The closed opening and surrounding triangles in physical coordinates

The vertex data determine positive projective coordinates throughout
the reference triangle. The opening and all seven surrounding triangles
land inside the prescribed face.
-/
namespace PolyHex.Prescribed.OpeningChart
open Cubical Set

noncomputable section
variable {S : Set X} {x : X} {u : X → ℝ} (C : OpeningChart S x u)

def cap : Set X := Projection.F C.e.toLinearMap '' Aperture.cap C.ref

def ring (k : Fin 7) : Set X := Projection.F C.e.toLinearMap '' Aperture.ring C.ref k

def corner (j : Fin 4) : X := Projection.F C.e.toLinearMap (Aperture.corner C.ref j)

theorem pos_ref (j : Fin 3) : 0 < Projection.D C.e.toLinearMap (C.ref j) :=
  (C.denom j).symm ▸ C.pos j

theorem realizes :
    Frame.Realizes C.e.toLinearMap C.ref C.target (fun j => u (C.target j)) := by
  apply Frame.realizes_of_equiv _ _ _ _ C.pos
  intro j
  have h := RealWeights.vertex_image C.e.toLinearMap (C.pos_ref j) (C.send j)
  rw [← C.denom]
  exact h

theorem positive_on : Projection.PositiveOn C.e.toLinearMap (Tri C.ref) :=
  C.realizes.positive

theorem injective_on : InjOn (Projection.F C.e.toLinearMap) (Tri C.ref) :=
  Projection.injOn_of_homogeneous C.e.injective C.positive_on

theorem image_tri : Projection.F C.e.toLinearMap '' Tri C.ref = S :=
  C.realizes.hull.trans C.hull

theorem cap_hull : C.cap = convexHull ℝ (range C.corner) := by
  have pos : Projection.PositiveOn C.e.toLinearMap (range (Aperture.corner C.ref)) := by
    rintro _ ⟨i,rfl⟩
    exact C.positive_on (Aperture.corner_mem _ _)
  rw [cap,Aperture.cap,Projection.image_convexHull pos,← range_comp]
  rfl

theorem cap_sub : C.cap ⊆ S := by
  refine (image_mono (f := Projection.F C.e.toLinearMap)
    (show Aperture.cap C.ref ⊆ Tri C.ref from ?_)).trans C.image_tri.subset
  apply convexHull_min _ (convex_convexHull _ _)
  rintro _ ⟨i,rfl⟩
  exact Aperture.corner_mem _ _

theorem ring_sub (k : Fin 7) : C.ring k ⊆ S := by
  refine (image_mono (f := Projection.F C.e.toLinearMap)
    (show Aperture.ring C.ref k ⊆ Tri C.ref from ?_)).trans C.image_tri.subset
  apply convexHull_min _ (convex_convexHull _ _)
  rintro _ ⟨i,rfl⟩
  rcases Aperture.ring_source C.ref k i with h|⟨j,h⟩
  · exact subset_convexHull _ _ h
  · exact h ▸ Aperture.corner_mem C.ref j

#print axioms cap
#print axioms ring
#print axioms corner
#print axioms pos_ref
#print axioms realizes
#print axioms positive_on
#print axioms injective_on
#print axioms image_tri
#print axioms cap_hull
#print axioms cap_sub
#print axioms ring_sub

end
end PolyHex.Prescribed.OpeningChart
