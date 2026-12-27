import LayerPair
import LinearSolid
import RadialSweep

/-!
# Ordered solids for the upper and lower reflection layers

Reflection acts on the three-dimensional cell by a linear equivalence.
The facet numbering is therefore common to both halves.
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed
noncomputable section

def flatFlip : X ≃ₗ[ℝ] X := flat.symm.trans (flip.trans flat)

theorem flatFlip_apply (v : Point) : flatFlip (flat v) = flat (mirror v) := by
  change flat (flip (flat.symm (flat v))) = _
  rw [flat.symm_apply_apply,flip_apply]

theorem flatFlip_image (G : Set Point) : flatFlip '' (flat '' G) = flat '' (mirror '' G) := by
  rw [image_image,image_image]
  exact image_congr (fun v _ => flatFlip_apply v)

variable {ι : Type*} (P : Supports ι) (g : Quad) (i : ι)
  (face : ∀ v ∈ flat.symm '' g.body, P.n i v.1 + P.a i * v.2 = P.c i)
  (up : ∀ v ∈ flat.symm '' g.body, 0 ≤ v.2)

def layerSolid (b : Bool) : SolidHex :=
  if b then solidB P g i face up else solidA P g i face

def sideSolid (m b : Bool) : SolidHex :=
  if m then (layerSolid P g i face up b).linear flatFlip else layerSolid P g i face up b

theorem layerSolid_body (b : Bool) :
    (layerSolid P g i face up b).cell.body = flat '' layer P b (flat.symm '' g.body) := by
  cases b
  · exact solidA_body P g i face
  · exact solidB_body P g i face up

theorem sideSolid_body (m b : Bool) :
    (sideSolid P g i face up m b).cell.body = flat '' sideLayer P m b (flat.symm '' g.body) := by
  cases m
  · exact layerSolid_body P g i face up b
  · change ((layerSolid P g i face up b).linear flatFlip).cell.body =
      flat '' (mirror '' layer P b (flat.symm '' g.body))
    rw [SolidHex.linear_body,layerSolid_body,flatFlip_image]

theorem sideSolid_cap (m : Bool) :
    ((sideSolid P g i face up m false).face 4).body =
      flat '' (if m then mirror '' (flat.symm '' g.body) else flat.symm '' g.body) := by
  cases m
  · exact (solidA_bottom P g i face).trans (flat_radial_patch g).symm
  · change (((solidA P g i face).linear flatFlip).face 4).body =
      flat '' (mirror '' (flat.symm '' g.body))
    rw [SolidHex.linear_face,solidA_bottom,← flatFlip_image,flat_radial_patch]

theorem sideSolid_cap_vertex (m : Bool) (j : Fin 4) :
    ((sideSolid P g i face up m false).face 4).v j =
      if m then flatFlip (g.v j) else g.v j := by
  cases m
  · exact congrFun (solidA_lower P g i face) j
  · change (((solidA P g i face).linear flatFlip).face 4).v j = flatFlip (g.v j)
    rw [SolidHex.linear_vertex,solidA_lower]

theorem sideSolid_middle (m : Bool) :
    ((sideSolid P g i face up m false).face 5).body =
      ((sideSolid P g i face up m true).face 4).body := by
  cases m
  · exact solid_middle P g i face up
  · change (((solidA P g i face).linear flatFlip).face 5).body =
      (((solidB P g i face up).linear flatFlip).face 4).body
    rw [SolidHex.linear_face,SolidHex.linear_face,solid_middle P g i face up]

theorem sideSolid_boundary [Fintype ι] [Nonempty ι]
    (sg : flat.symm '' g.body ⊆ surface P) (m b : Bool) :
    (sideSolid P g i face up m b).cell.body ∩ flat '' (surface P ∪ mirror '' surface P) =
      if b then ∅ else ((sideSolid P g i face up m false).face 4).body := by
  rw [sideSolid_body,← image_inter flat.injective,sideLayer_boundary P sg m b,
    sideSolid_cap P g i face up m]
  cases b <;> simp

#print axioms flatFlip
#print axioms flatFlip_apply
#print axioms flatFlip_image
#print axioms layerSolid
#print axioms sideSolid
#print axioms layerSolid_body
#print axioms sideSolid_body
#print axioms sideSolid_cap
#print axioms sideSolid_cap_vertex
#print axioms sideSolid_middle
#print axioms sideSolid_boundary

end
end PolyHex.Reflection
