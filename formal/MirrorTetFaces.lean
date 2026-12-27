import MirrorTetHull
import RadialCaps

/-!
# The three upper triangles

The two split triangles are ordered from the fixed endpoint to the
upper vertex and then to the midpoint. Each of the three
triangles is the face of the upper tetrahedron opposite one vertex.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection TrianglePlanes
noncomputable section

def slot : Fin 3 → Fin 3 → Fin 4 := ![![2,0,1],![0,2,3],![1,2,3]]
def omitted : Fin 3 → Fin 4 := ![3,1,0]
def mask (k : Fin 3) : Set (Fin 4) := {a | a ≠ omitted k}
def face (k : Fin 3) := halfVertices ∘ slot k
def patch (k : Fin 3) : Set Point := flat.symm '' Tri (face k)

theorem face_zero : face 0 = ![u,i,j] := by funext a; fin_cases a <;> rfl
theorem face_one : face 1 = ![i,u,m] := by funext a; fin_cases a <;> rfl
theorem face_two : face 2 = ![j,u,m] := by funext a; fin_cases a <;> rfl

theorem slot_injective (k : Fin 3) : Function.Injective (slot k) := by
  exact (by decide : ∀ a b c, slot a b = slot a c → b = c) k

theorem slot_range (k : Fin 3) : range (slot k) = mask k := by
  ext a
  change (∃ b, slot k b = a) ↔ a ≠ omitted k
  exact (by decide : ∀ c d, (∃ b, slot c b = d) ↔ d ≠ omitted c) k a

theorem face_indep (k : Fin 3) : AffineIndependent ℝ (face k) :=
  half_indep.comp_embedding (⟨slot k,slot_injective k⟩ : Fin 3 ↪ Fin 4)

theorem face_rational (k a : Fin 3) : RationalPoint (face k a) := by
  change RationalPoint (halfVertices (slot k a))
  generalize slot k a = d
  intro c
  fin_cases d <;> fin_cases c <;> first
    | exact Rational.Scalar.zero
    | exact Rational.Scalar.one
    | exact ⟨-1,by norm_num [halfVertices,i,j,u,m]⟩

theorem flat_patch (k : Fin 3) : flat '' patch k = Tri (face k) := by
  simp [patch,image_image]

theorem tri_mask (k : Fin 3) :
    Tri (face k) = convexHull ℝ (halfVertices '' mask k) := by
  rw [Tri,face,range_comp,slot_range]

theorem tri_mem (k : Fin 3) (x : X) :
    x ∈ Tri (face k) ↔ x ∈ Tet halfVertices ∧ bary half_indep x (omitted k) = 0 := by
  rw [tri_mask,mem_subface half_indep]
  simp [mask]

theorem omitted_zero (k : Fin 3) (z : Point) :
    bary half_indep (flat z) (omitted k) = 0 ↔ P.n k z.1 + P.a k * z.2 = P.c k := by
  rw [half_weights,support_eq]
  fin_cases k
  · change (1 + z.1 1 - 2*z.2)/2 = 0 ↔ -z.1 1 + 2*z.2 = 1
    constructor <;> intro h <;> linarith only [h]
  · change (1 - z.1 1 + 2*z.1 0)/4 = 0 ↔ -2*z.1 0 + z.1 1 = 1
    constructor <;> intro h <;> linarith only [h]
  · change (1 - z.1 1 - 2*z.1 0)/4 = 0 ↔ 2*z.1 0 + z.1 1 = 1
    constructor <;> intro h <;> linarith only [h]

theorem mem_patch (k : Fin 3) (z : Point) :
    z ∈ patch k ↔ z ∈ upper P ∧ P.n k z.1 + P.a k * z.2 = P.c k := by
  rw [← flat.injective.mem_set_image,flat_patch,tri_mem,half_mem,omitted_zero]

theorem surface_cover : (⋃ k, patch k) = surface P := by
  ext z
  simp only [mem_iUnion,mem_patch]
  exact ⟨fun ⟨k,hz,eq⟩ => ⟨hz,k,eq⟩,fun ⟨hz,k,eq⟩ => ⟨k,hz,eq⟩⟩

theorem flat_surface_cover :
    flat '' surface P = Tri (face 0) ∪ Tri (face 1) ∪ Tri (face 2) := by
  rw [← surface_cover,image_iUnion]
  simp only [flat_patch]
  ext x
  rw [mem_iUnion,mem_union,mem_union]
  constructor
  · rintro ⟨k,hk⟩
    fin_cases k
    · exact Or.inl (Or.inl hk)
    · exact Or.inl (Or.inr hk)
    · exact Or.inr hk
  · rintro ((h|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem patch_sub (k : Fin 3) : patch k ⊆ surface P :=
  (subset_iUnion patch k).trans surface_cover.subset

theorem tri_extreme (k : Fin 3) : IsExtreme ℝ (Tet halfVertices) (Tri (face k)) := by
  rw [tri_mask,← StellarMap.eval_face,Tet,← StellarMap.eval_simplex]
  exact StellarMap.eval_extreme half_indep (Subset.refl _) (Stellar.face_extreme _)

theorem patch_extreme (k : Fin 3) : IsExtreme ℝ (upper P) (patch k) := by
  apply radial_flat_extreme_iff.mp
  rw [upper_eq,flat_patch]
  exact tri_extreme k

theorem meet (k l : Fin 3) : IsExtreme ℝ (patch k) (patch k ∩ patch l) :=
  ((patch_extreme k).inter (patch_extreme l)).mono (patch_extreme k).1 inter_subset_left

theorem tri_meet (k l : Fin 3) :
    IsExtreme ℝ (Tri (face k)) (Tri (face k) ∩ Tri (face l)) :=
  ((tri_extreme k).inter (tri_extreme l)).mono (tri_extreme k).1 inter_subset_left

theorem tri_vertex (k : Fin 3) (d : Fin 4) :
    halfVertices d ∈ Tri (face k) ↔ d ≠ omitted k := by
  rw [tri_mem,bary_vertex,and_iff_right
    (show halfVertices d ∈ Tet halfVertices from subset_convexHull ℝ _ (mem_range_self d))]
  simp

theorem tri_injective : Function.Injective (fun k => Tri (face k)) := by
  intro k l eq
  have inj : Function.Injective omitted := by
    exact (by decide : ∀ a b, omitted a = omitted b → a = b)
  apply inj
  by_contra ne
  have mem := (tri_vertex l (omitted k)).mpr ne
  change Tri (face k) = Tri (face l) at eq
  rw [← eq] at mem
  exact (tri_vertex k (omitted k)).mp mem rfl

theorem patch_injective : Function.Injective patch := by
  intro k l eq
  apply tri_injective
  change Tri (face k) = Tri (face l)
  rw [← flat_patch,← flat_patch,eq]

#print axioms face_zero
#print axioms face_one
#print axioms face_two
#print axioms slot_injective
#print axioms slot_range
#print axioms face_indep
#print axioms face_rational
#print axioms flat_patch
#print axioms tri_mask
#print axioms tri_mem
#print axioms omitted_zero
#print axioms mem_patch
#print axioms surface_cover
#print axioms flat_surface_cover
#print axioms patch_sub
#print axioms tri_extreme
#print axioms patch_extreme
#print axioms meet
#print axioms tri_meet
#print axioms tri_vertex
#print axioms tri_injective
#print axioms patch_injective

end
end PolyHex.MirrorTet
