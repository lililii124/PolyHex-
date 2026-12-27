import SolidHex

/-!
# Linear transport of a solid hexahedron

The homogeneous lift fixes the last coordinate, so its projective
action agrees with the original linear equivalence on all of space.
It preserves the labels of the eight corners and the six facets.
-/
noncomputable section
namespace PolyHex.Projection
open Set
variable (e : X ≃ₗ[ℝ] X)

private def front (z : H) : X := fun i => z i.castSucc

private theorem block_linear (z : H) :
    block e.toLinearMap 0 0 1 z =
      Fin.snoc (α := fun _ : Fin 4 => ℝ) (e (front z)) (z 3) := by
  change Fin.snoc (α := fun _ : Fin 4 => ℝ) (e (front z) + z 3 • (0 : X))
    ((0 : X →ₗ[ℝ] ℝ) (front z) + z 3 * 1) = _
  simp

private theorem block_inverse :
    Function.LeftInverse (block e.symm.toLinearMap 0 0 1) (block e.toLinearMap 0 0 1) := by
  intro z
  have fst : front (block e.toLinearMap 0 0 1 z) = e (front z) := by
    rw [block_linear]
    exact funext (fun i => Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) _ _ i)
  have lst : block e.toLinearMap 0 0 1 z 3 = z 3 := by
    rw [block_linear]
    exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) _ _
  rw [block_linear e.symm,fst,lst,e.symm_apply_apply]
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact Fin.snoc_last (α := fun _ : Fin 4 => ℝ) _ _
  · exact Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) _ _ j

def linearLift : H ≃ₗ[ℝ] H where
  toLinearMap := block e.toLinearMap 0 0 1
  invFun := block e.symm.toLinearMap 0 0 1
  left_inv := block_inverse e
  right_inv := block_inverse e.symm

theorem linear_positive (s : Set X) : PositiveOn (linearLift e).toLinearMap s := by
  intro x _
  change 0 < D (block e.toLinearMap 0 0 1) x
  simp [denominator_block]

theorem linear_image : F (linearLift e).toLinearMap = e := by
  funext x
  change F (block e.toLinearMap 0 0 1) x = e x
  simp [image_block]

#print axioms linearLift
#print axioms linear_positive
#print axioms linear_image
end PolyHex.Projection

namespace PolyHex.Prescribed.SolidHex
open Cubical
open Projection (linearLift linear_positive linear_image)
variable (c : SolidHex) (e : X ≃ₗ[ℝ] X)

def linear : SolidHex := c.map (linearLift e) (linear_positive e c.cell.body)

theorem linear_body : (c.linear e).cell.body = e '' c.cell.body := by
  rw [linear,map_body,linear_image]

theorem linear_corner (u : Corner) : (c.linear e).cell.corner u = e (c.cell.corner u) := by
  rw [linear,map_corner,linear_image]

theorem linear_face (f : Fin 6) : ((c.linear e).face f).body = e '' (c.face f).body := by
  rw [linear,map_face,linear_image]

theorem linear_vertex (f : Fin 6) (j : Fin 4) :
    ((c.linear e).face f).v j = e ((c.face f).v j) := by
  rw [linear,map_vertex,linear_image]

#print axioms linear
#print axioms linear_body
#print axioms linear_corner
#print axioms linear_face
#print axioms linear_vertex
end PolyHex.Prescribed.SolidHex
end
