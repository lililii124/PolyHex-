import RadialHull
import RadialSolid

/-!
# Two ordered reflection cells over one upper quadrilateral

The first cell starts at the prescribed quadrilateral. Its inner face
becomes the outer face of the second cell, with the same vertex order.
The second cut has height zero and uses the center below the mirror.
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed
noncomputable section

variable {ι : Type*} (P : Supports ι) (g : Quad) (i : ι)
  (face : ∀ v ∈ flat.symm '' g.body, P.n i v.1 + P.a i * v.2 = P.c i)
  (up : ∀ v ∈ flat.symm '' g.body, 0 ≤ v.2)

def radialNormal : X →ₗ[ℝ] ℝ :=
  (((P.n i).comp (LinearMap.fst ℝ Plane ℝ)) +
    P.a i • LinearMap.snd ℝ Plane ℝ).comp flat.symm.toLinearMap

theorem radialNormal_flat (v : Point) :
    radialNormal P i (flat v) = P.n i v.1 + P.a i * v.2 := by
  change P.n i (flat.symm (flat v)).1 + P.a i * (flat.symm (flat v)).2 = _
  rw [flat.symm_apply_apply]

theorem radial_vertex (j : Fin 4) : flat.symm (g.v j) ∈ flat.symm '' g.body :=
  mem_image_of_mem _ (g.corners j).1

include face in
theorem radial_outer (j : Fin 4) : radialNormal P i (g.v j) = P.c i :=
  face _ (radial_vertex g j)

theorem radial_apex : radialNormal P i (flat (0,P.η)) = P.η * P.a i := by
  rw [radialNormal_flat]
  simp [mul_comm]

include face in
theorem radial_middle (j : Fin 4) :
    radialNormal P i (Radial.q g (flat (0,P.η)) (fun _ => 1/2) j) =
      (P.c i + P.η * P.a i) / 2 := by
  rw [Radial.q_eval,radial_outer P g i face,radial_apex]
  ring

def solidA : SolidHex :=
  Radial.solid g (flat (0,P.η)) (fun _ => 1/2)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (radialNormal P i) (radialNormal P i)
    (radial_outer P g i face) ((radial_apex P i).trans_lt (P.inside i))
    (radial_middle P g i face) (by rw [radial_apex]; linarith only [P.inside i])

theorem solidA_lower :
    ((solidA P g i face).face 4).v = g.v := by
  rw [solidA,Radial.solid_bottom_order]

theorem solidA_upper (j : Fin 4) :
    ((solidA P g i face).face 5).v j = flat (q P (flat.symm (g.v j))) := by
  rw [solidA,Radial.solid_top_order,Radial.q,q_center,map_add,map_smul,map_sub,
    flat.apply_symm_apply]

theorem solidA_plane (j : Fin 4) :
    radialNormal P i (((solidA P g i face).face 5).v j) =
      (P.c i + P.η * P.a i) / 2 := by
  rw [solidA,Radial.solid_top_order]
  exact radial_middle P g i face j

theorem below_middle :
    radialNormal P i (flat (0,-P.η)) < (P.c i + P.η * P.a i) / 2 := by
  rw [radialNormal_flat]
  simp only [map_zero,zero_add,mul_neg]
  linarith only [P.inside i,mul_nonneg P.pos.le (P.up i)]

def ratioB (j : Fin 4) := 2 * k₀ P (flat.symm (g.v j))

include up in
theorem ratioB_bounds (j : Fin 4) : 0 < ratioB P g j ∧ ratioB P g j < 1 :=
  radial_ratio P (up _ (radial_vertex g j))

include up in
theorem radial_mirror (j : Fin 4) :
    Radial.q ((solidA P g i face).face 5) (flat (0,-P.η)) (ratioB P g) j =
      flat (r P (flat.symm (g.v j)),0) := by
  rw [Radial.q,solidA_upper,r_center P (up _ (radial_vertex g j)),map_add,map_smul,map_sub]
  rfl

def solidB : SolidHex :=
  Radial.solid ((solidA P g i face).face 5) (flat (0,-P.η)) (ratioB P g)
    (fun j => (ratioB_bounds P g up j).1) (fun j => (ratioB_bounds P g up j).2)
    (radialNormal P i) (LinearMap.proj (2 : Fin 3)) (b := 0)
    (solidA_plane P g i face) (below_middle P i)
    (fun j => by rw [radial_mirror P g i face up]; rfl) (neg_lt_zero.mpr P.pos)

theorem solidB_lower :
    ((solidB P g i face up).face 4).v = ((solidA P g i face).face 5).v := by
  rw [solidB,Radial.solid_bottom_order]

theorem solidB_upper (j : Fin 4) :
    ((solidB P g i face up).face 5).v j = flat (r P (flat.symm (g.v j)),0) := by
  rw [solidB,Radial.solid_top_order,radial_mirror P g i face up]

theorem radial_patch :
    flat.symm '' g.body = convexHull ℝ (range (flat.symm ∘ g.v)) := by
  rw [Quad.body,range_comp]
  exact flat.symm.toLinearMap.image_convexHull _

theorem radial_convex : Convex ℝ (flat.symm '' g.body) := by
  rw [radial_patch]
  exact convex_convexHull ℝ _

theorem solidA_bottom : ((solidA P g i face).face 4).body = g.body := by
  rw [solidA,Radial.solid_bottom]

theorem solidA_top :
    ((solidA P g i face).face 5).body = flat '' (q P '' (flat.symm '' g.body)) := by
  rw [Quad.body,radial_patch,q_hull,flat_convexHull,← range_comp,← range_comp]
  exact congrArg (fun f => convexHull ℝ (range f)) (funext (solidA_upper P g i face))

theorem solidB_bottom :
    ((solidB P g i face up).face 4).body = flat '' (q P '' (flat.symm '' g.body)) := by
  rw [solidB,Radial.solid_bottom,solidA_top]

theorem solidB_top :
    ((solidB P g i face up).face 5).body =
      flat '' ((fun v => (r P v,(0 : ℝ))) '' (flat.symm '' g.body)) := by
  have above : ∀ v ∈ range (flat.symm ∘ g.v), 0 ≤ v.2 := by
    rintro _ ⟨j,rfl⟩
    exact up _ (radial_vertex g j)
  rw [Quad.body,radial_patch,r_hull P above,flat_convexHull,← range_comp,← range_comp]
  exact congrArg (fun f => convexHull ℝ (range f)) (funext (solidB_upper P g i face up))

theorem solidA_hull :
    (solidA P g i face).cell.body =
      convexHull ℝ (g.body ∪ flat '' (q P '' (flat.symm '' g.body))) := by
  rw [← solidA_top P g i face,solidA,Radial.solid_body,Radial.solid_top]

theorem solidB_hull :
    (solidB P g i face up).cell.body =
      convexHull ℝ (flat '' (q P '' (flat.symm '' g.body)) ∪
        flat '' ((fun v => (r P v,(0 : ℝ))) '' (flat.symm '' g.body))) := by
  rw [← solidB_top P g i face up,← solidA_top P g i face,solidB,
    Radial.solid_body,Radial.solid_top]

#print axioms radialNormal
#print axioms radialNormal_flat
#print axioms radial_vertex
#print axioms radial_outer
#print axioms radial_apex
#print axioms radial_middle
#print axioms solidA
#print axioms solidA_lower
#print axioms solidA_upper
#print axioms solidA_plane
#print axioms below_middle
#print axioms ratioB_bounds
#print axioms radial_mirror
#print axioms solidB
#print axioms solidB_lower
#print axioms solidB_upper
#print axioms radial_patch
#print axioms radial_convex
#print axioms solidA_bottom
#print axioms solidA_top
#print axioms solidB_bottom
#print axioms solidB_top
#print axioms solidA_hull
#print axioms solidB_hull

end
end PolyHex.Reflection
