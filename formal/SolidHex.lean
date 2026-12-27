import ProjectFaces
import ProjectInterior

/-!
# Full-dimensional cubical cells with six recorded facets

A positive projective change of coordinates preserves the corner and
face indices. Pullback of arbitrary target facets gives completeness
of the transported list, including for a non-affine chart.
-/
namespace PolyHex.Prescribed
open Set Cubical

structure SolidHex where
  cell : HexCell
  full : (interior cell.body).Nonempty
  face : Fin 6 → Quad
  distinct : Function.Injective (fun f => (face f).body)
  listed : ∀ S, Facet cell.body S ↔ ∃ f, (face f).body = S

namespace SolidHex
open Projection (H F PositiveOn)
variable (c : SolidHex)

theorem facet (f : Fin 6) : Facet c.cell.body (c.face f).body :=
  (c.listed _).mpr ⟨f,rfl⟩

theorem face_sub (f : Fin 6) : (c.face f).body ⊆ c.cell.body :=
  (c.facet f).1.2.2.2.1

variable (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap c.cell.body)

include hp in
theorem face_positive (f : Fin 6) : PositiveOn e.toLinearMap (c.face f).body :=
  fun _ hx => hp (c.face_sub f hx)

noncomputable def map : SolidHex where
  cell := Projection.mapCell c.cell e.injective hp
  full := (Projection.interior_nonempty_iff e hp).mpr c.full
  face := fun f => Projection.mapQuad (c.face f) e.injective (c.face_positive e hp f)
  distinct := by
    intro f g eq
    have hi := Projection.injOn_of_homogeneous e.injective hp
    simp only [Projection.mapQuad_body] at eq
    exact c.distinct ((hi.image_eq_image_iff (c.face_sub f) (c.face_sub g)).mp eq)
  listed := by
    intro S
    rw [Projection.mapCell_body]
    have hi := Projection.injOn_of_homogeneous e.injective hp
    constructor
    · intro h
      obtain ⟨T,⟨ht,eq⟩,_⟩ := Projection.facet_preimage hp hi c.cell.convex h
      obtain ⟨f,rfl⟩ := (c.listed T).mp ht
      exact ⟨f,(Projection.mapQuad_body _ e.injective (c.face_positive e hp f)).trans eq⟩
    · rintro ⟨f,rfl⟩
      rw [Projection.mapQuad_body]
      exact (Projection.image_facet_iff hp hi c.cell.convex (c.face_sub f)).mpr (c.facet f)

theorem map_body : (c.map e hp).cell.body = F e.toLinearMap '' c.cell.body := rfl

theorem map_corner (u : Corner) :
    (c.map e hp).cell.corner u = F e.toLinearMap (c.cell.corner u) := rfl

theorem map_face (f : Fin 6) :
    ((c.map e hp).face f).body = F e.toLinearMap '' (c.face f).body :=
  Projection.mapQuad_body _ e.injective (c.face_positive e hp f)

theorem map_vertex (f : Fin 6) (j : Fin 4) :
    ((c.map e hp).face f).v j = F e.toLinearMap ((c.face f).v j) := rfl

#print axioms SolidHex
#print axioms facet
#print axioms face_sub
#print axioms face_positive
#print axioms map
#print axioms map_body
#print axioms map_corner
#print axioms map_face
#print axioms map_vertex

end SolidHex
end PolyHex.Prescribed
