import PanelContacts
import FacetMultiplicity

/-!
# Assembly of the reflection mesh

The upper side contributes two cells per panel. The reflected side
contributes two more. A single cell straddles each edge on the mirror.
-/
namespace PolyHex.Reflection
open Set Prescribed Cubical
noncomputable section

theorem slot_card {κ τ : Type} [Finite κ] [Finite τ] :
    Nat.card (Slot κ τ) = 2 * Nat.card (Bool × κ) + Nat.card τ := by
  letI := Fintype.ofFinite κ
  letI := Fintype.ofFinite τ
  simp [Slot,Nat.card_eq_fintype_card]

namespace Panels
variable {ι κ τ : Type} {P : Supports ι} (D : Panels P κ τ)

def hex : Slot κ τ → SolidHex
  | .inl (m,b,i) => sideSolid P (D.g i) (D.wall i) (D.equation i) (D.patch_up i) m b
  | .inr j => beltHex P (rim_independent P (D.edge_sub j) (D.ne j))

theorem hex_body (s) : (D.hex s).cell.body = flat '' D.shape s := by
  rcases s with ⟨m,b,i⟩|j
  · exact sideSolid_body P (D.g i) (D.wall i) (D.equation i) (D.patch_up i) m b
  · exact beltHex_body P (rim_independent P (D.edge_sub j) (D.ne j))

def panel (m : Bool) (i : κ) : Set X :=
  if m then flatFlip '' (D.g i).body else (D.g i).body

theorem panel_image (m i) :
    D.panel m i = flat '' (if m then mirror '' D.patch i else D.patch i) := by
  cases m
  · exact (flat_radial_patch _).symm
  · exact ((congrArg (flatFlip '' ·) (flat_radial_patch (D.g i))).symm).trans
      (flatFlip_image (D.patch i))

theorem cap_body (m i) : ((D.hex (.inl (m,false,i))).face 4).body = D.panel m i :=
  (sideSolid_cap P (D.g i) (D.wall i) (D.equation i) (D.patch_up i) m).trans
    (D.panel_image m i).symm

theorem cap_vertex (m i u) : ((D.hex (.inl (m,false,i))).face 4).v u =
    if m then flatFlip ((D.g i).v u) else (D.g i).v u :=
  sideSolid_cap_vertex P (D.g i) (D.wall i) (D.equation i) (D.patch_up i) m u

variable [Fintype ι] [Nonempty ι]

def mesh : Mesh (flat '' solid P) (Slot κ τ) where
  cell := fun s => (D.hex s).cell
  cover := by
    intro x
    simp only [D.hex_body,mem_image,D.shape_cover]
    constructor
    · rintro ⟨z,⟨s,hz⟩,rfl⟩
      exact ⟨s,z,hz,rfl⟩
    · rintro ⟨s,z,hz,rfl⟩
      exact ⟨z,⟨s,hz⟩,rfl⟩
  meet := by
    intro s t
    rw [hex_body,hex_body,← image_inter flat.injective]
    exact flat_extreme (D.shape_contact s t)

theorem mesh_cell (s) : D.mesh.cell s = (D.hex s).cell := rfl

theorem regular : FacetGeometry.Regular D.mesh := by
  refine ⟨fun s => (D.hex s).full,?_⟩
  intro s t h
  change (D.hex s).cell.body = (D.hex t).cell.body at h
  rw [hex_body,hex_body] at h
  exact D.shape_injective (Set.image_injective.mpr flat.injective h)

theorem cap (m i) : Facet (D.mesh.cell (.inl (m,false,i))).body (D.panel m i) := by
  rw [← D.cap_body]
  exact (D.hex _).facet 4

theorem boundary_layer (m b i) :
    (D.mesh.cell (.inl (m,b,i))).body ∩ flat '' (surface P ∪ mirror '' surface P) =
      if b then ∅ else D.panel m i := by
  rw [mesh_cell,hex_body,← image_inter flat.injective]
  change flat '' (sideLayer P m b (D.patch i) ∩ _) = _
  rw [sideLayer_boundary P (D.patch_sub i),panel_image]
  cases b <;> simp

theorem boundary_belt (j) :
    (D.mesh.cell (.inr j)).body ∩ flat '' (surface P ∪ mirror '' surface P) =
      segment ℝ (flat ((D.edge j).1,0)) (flat ((D.edge j).2,0)) :=
  beltHex_boundary P (rim_independent P (D.edge_sub j) (D.ne j)) (D.edge_sub j)

#print axioms hex_body
#print axioms panel_image
#print axioms cap_body
#print axioms cap_vertex
#print axioms mesh
#print axioms regular
#print axioms cap
#print axioms boundary_layer
#print axioms boundary_belt
end Panels
#print axioms slot_card
end
end PolyHex.Reflection
