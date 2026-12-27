import CubePosetWalls
import HexLattice

/-!
# The complete cubical face poset in geometric space

The ordered sets include the empty face and the whole polytope.
Taking the convex hull of a coordinate product and intersecting a face
with the labeled corners are inverse inclusion-preserving maps.
This gives an order isomorphism with the faces of the unit cube.
-/
namespace PolyHex.Cubical
open Set
open CubeExample (coords)

/-- The geometric face poset, ordered by inclusion. -/
abbrev FacePoset (B : Set X) := {S : Set X // Convex ℝ S ∧ IsExtreme ℝ B S}

namespace HexCell
variable (c : HexCell)

theorem subcube_extreme {U : Set Corner} (h : Subcube U) :
    IsExtreme ℝ c.body (c.cornerHull U) := by
  rcases U.eq_empty_or_nonempty with rfl|⟨u,hu⟩
  · rw [cornerHull,image_empty,convexHull_empty]
    exact ⟨empty_subset _,fun _ _ _ _ _ hx => hx.elim⟩
  obtain ⟨D,prod⟩ := h
  have layer (i : Fin 3) : ∃ S, Convex ℝ S ∧ IsExtreme ℝ c.body S ∧
      ∀ v, c.corner v ∈ S ↔ coords v i ∈ D i := by
    by_cases all : D i = univ
    · refine ⟨c.body,c.convex,IsExtreme.refl _ _,fun v => ?_⟩
      rw [all]
      exact ⟨fun _ => mem_univ _,fun _ => c.inside v⟩
    obtain ⟨S,cv,ex,hit⟩ := c.wall_face u i
    have inD := (prod u).mp hu i
    have single (b : Bool) : b ∈ D i ↔ b = coords u i := by
      refine ⟨fun hb => ?_,fun e => e.symm ▸ inD⟩
      by_contra ne
      apply all
      apply eq_univ_of_forall
      intro t
      rcases (by decide : ∀ a b : Bool, a ≠ b → ∀ z, z = a ∨ z = b) _ _ ne t with rfl|ht
      · exact hb
      · exact ht.symm ▸ inD
    exact ⟨S,cv,ex,fun v => (hit v).trans (single _).symm⟩
  choose S cv ex hit using layer
  have he := isExtreme_iInter ex
  have corners : c.corner ⁻¹' (⋂ i, S i) = U := by
    ext v
    simp only [mem_preimage,mem_iInter,hit,prod]
  have eq := c.face_generated (convex_iInter cv) he
  rw [corners] at eq
  rw [eq]
  exact he

theorem face_iff_subcube (S : Set X) :
    Convex ℝ S ∧ IsExtreme ℝ c.body S ↔
      ∃ U : Set Corner, Subcube U ∧ c.cornerHull U = S := by
  constructor
  · rintro ⟨cv,ex⟩
    exact ⟨_,c.face_subcube cv ex,c.face_generated cv ex⟩
  · rintro ⟨U,h,rfl⟩
    exact ⟨convex_convexHull ℝ _,c.subcube_extreme h⟩

def faceOrderIso : {U : Set Corner // Subcube U} ≃o FacePoset c.body where
  toFun U := ⟨c.cornerHull U.1,convex_convexHull ℝ _,c.subcube_extreme U.2⟩
  invFun S := ⟨c.corner ⁻¹' S.1,c.face_subcube S.2.1 S.2.2⟩
  left_inv U := Subtype.ext (c.cornerHull_preimage _)
  right_inv S := Subtype.ext (c.face_generated S.2.1 S.2.2)
  map_rel_iff' := by
    intro U V
    change c.cornerHull U.val ⊆ c.cornerHull V.val ↔ U.val ⊆ V.val
    refine ⟨fun h => ?_,fun h => convexHull_mono (image_mono h)⟩
    have sub : c.corner ⁻¹' c.cornerHull U.val ⊆ c.corner ⁻¹' c.cornerHull V.val :=
      preimage_mono h
    rwa [c.cornerHull_preimage,c.cornerHull_preimage] at sub

def unitCubeIso : FacePoset c.body ≃o FacePoset CubeExample.cube :=
  c.faceOrderIso.symm.trans CubeExample.cell.faceOrderIso

theorem interior_nonempty : (interior c.body).Nonempty := by
  obtain ⟨P⟩ := c.exists_planes
  rw [c.hull]
  exact P.full

theorem facet_iff (S : Set X) :
    Prescribed.Facet c.body S ↔ ∃ f, HexSupport.sideBody c.corner f = S := by
  obtain ⟨P⟩ := c.exists_planes
  rw [c.hull]
  exact P.facet_iff S

#print axioms subcube_extreme
#print axioms face_iff_subcube
#print axioms faceOrderIso
#print axioms unitCubeIso
#print axioms interior_nonempty
#print axioms facet_iff
end HexCell
#print axioms FacePoset
end PolyHex.Cubical

namespace PolyHex.Prescribed.Output
open Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (M : Output Q)

def unitCubeIso (i : Fin M.H) :
    FacePoset (M.mesh.cell i).body ≃o FacePoset CubeExample.cube :=
  (M.mesh.cell i).unitCubeIso

#print axioms unitCubeIso
end PolyHex.Prescribed.Output
