import MirrorTetSeams

/-!
# The three edges in the plane of reflection

The mirror is the vanishing set of barycentric coordinate 2 in the
upper tetrahedron. Intersecting it with each upper triangle gives
the complete segment between its two mirror endpoints.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection TrianglePlanes
noncomputable section

def foot (x : X) : Plane := (flat.symm x).1
def edge (k : Fin 3) : Plane × Plane := (foot (tip k false),foot (tip k true))

theorem level (z : Point) : bary half_indep (flat z) 2 = z.2 := by
  rw [half_weights]
  rfl

theorem tip_ground (k : Fin 3) (b : Bool) : flat (foot (tip k b),0) = tip k b := by
  fin_cases k <;> cases b <;> rfl

private theorem indices (k : Fin 3) (d : Fin 4) :
    (d ≠ tipSlot k false ∧ d ≠ tipSlot k true) ↔ d = 2 ∨ d = omitted k :=
  (by decide : ∀ k d, (d ≠ tipSlot k false ∧ d ≠ tipSlot k true) ↔
      d = 2 ∨ d = omitted k) k d

theorem edge_char (k : Fin 3) (x : X) :
    x ∈ segment ℝ (tip k false) (tip k true) ↔
    x ∈ Tri (face k) ∧ bary half_indep x 2 = 0 := by
  rw [tip,tip,segment_test,tri_mem]
  constructor
  · rintro ⟨h,t⟩
    have a := (indices k (omitted k)).mpr (Or.inr rfl)
    have b := (indices k 2).mpr (Or.inl rfl)
    exact ⟨⟨h,t _ a.1 a.2⟩,t _ b.1 b.2⟩
  · rintro ⟨⟨h,t⟩,s⟩
    refine ⟨h,?_⟩
    intro d a b
    rcases (indices k d).mp ⟨a,b⟩ with rfl|rfl
    · exact s
    · exact t

theorem edge_ground (k : Fin 3) {x : X} (h : x ∈ segment ℝ (tip k false) (tip k true)) :
    flat (foot x,0) = x := by
  have y := ((edge_char k x).mp h).2
  obtain ⟨z,rfl⟩ := flat.surjective x
  rw [level] at y
  rw [foot,flat.symm_apply_apply,← y]

theorem ground_segment (a b : Plane) (p : Plane) :
    p ∈ segment ℝ a b ↔ flat (p,0) ∈ segment ℝ (flat (a,0)) (flat (b,0)) := by
  rw [← flat_liftRim_segment,flat.injective.mem_set_image]
  exact ⟨fun h => ⟨h,rfl⟩,fun h => h.1⟩

theorem edge_patch (k : Fin 3) (p : Plane) :
    p ∈ strand (edge k) ↔ (p,0) ∈ patch k := by
  change p ∈ segment ℝ (foot (tip k false)) (foot (tip k true)) ↔ _
  rw [ground_segment,tip_ground,tip_ground,edge_char,level,and_iff_left rfl,
    ← flat.injective.mem_set_image (a:=(p,0)),flat_patch]

theorem rim_cover : (⋃ k, strand (edge k)) = Reflection.rim P := by
  ext p
  change _ ↔ (p,0) ∈ surface P
  rw [← surface_cover,mem_iUnion,mem_iUnion]
  exact exists_congr (fun k => edge_patch k p)

theorem rim_mem (p : Plane) :
    p ∈ Reflection.rim P ↔ ∃ k, flat (p,0) ∈ segment ℝ (tip k false) (tip k true) := by
  rw [← rim_cover,mem_iUnion]
  refine exists_congr (fun k => ?_)
  change p ∈ segment ℝ (foot (tip k false)) (foot (tip k true)) ↔ _
  rw [ground_segment,tip_ground,tip_ground]

#print axioms level
#print axioms tip_ground
#print axioms edge_char
#print axioms edge_ground
#print axioms ground_segment
#print axioms edge_patch
#print axioms rim_cover
#print axioms rim_mem
end
end PolyHex.MirrorTet
