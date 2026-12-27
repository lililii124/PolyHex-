import BeltContact

/-!
# The four contacts of a belt with the reflected layers

The upper part of the belt is exactly the original sector, including
its mirror-plane section. The two upper contact identities therefore
apply to the entire belt. Reflection gives the two lower identities.
-/
namespace PolyHex.Reflection
open Set
variable {ι : Type*} (P : Supports ι) {E : Set Plane} {G : Set Point}

theorem mirror_belt (E : Set Plane) : mirror '' beltBody P E = beltBody P E := by
  have invol : (fun x => mirror (mirror x)) = id := by
    funext x
    simp [mirror]
  rw [beltBody,image_union,image_image,invol,image_id,union_comm]

theorem mirror_inter_belt (G : Set Point) (E : Set Plane) :
    mirror '' G ∩ beltBody P E = mirror '' (G ∩ beltBody P E) := by
  rw [image_inter (show Function.Injective mirror from flip.injective),mirror_belt]

theorem belt_upper {z : Point} (hz : 0 ≤ z.2) :
    z ∈ beltBody P E ↔ z ∈ sector P E := by
  refine ⟨?_,Or.inl⟩
  rintro (h|⟨w,hw,rfl⟩)
  · exact h
  have zero := le_antisymm (show w.2 ≤ 0 from neg_nonneg.mp hz) hw.1
  have same : mirror w = w := Prod.ext rfl (show -w.2 = w.2 by rw [zero,neg_zero])
  rwa [same]

private theorem upper_inter_belt (up : ∀ z ∈ G, 0 ≤ z.2) :
    G ∩ beltBody P E = G ∩ sector P E :=
  Subset.antisymm (fun z h => ⟨h.1,(belt_upper P (up z h.1)).mp h.2⟩)
    (fun _ h => ⟨h.1,Or.inl h.2⟩)

variable [Fintype ι] [Nonempty ι]

theorem layerA_belt (hG : G ⊆ surface P) (hE : E ⊆ rim P) :
    layerA P G ∩ beltBody P E = layerA P (G ∩ liftRim E) := by
  rw [← layerA_sector P hG hE]
  apply upper_inter_belt
  rintro _ ⟨v,hv,t,ht,rfl⟩
  have pos : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 1/2) ht.1
  change 0 ≤ P.η + t * (v.2 - P.η)
  linarith only [mul_nonneg pos (hG hv).1.1,mul_le_mul_of_nonneg_right ht.2 P.pos.le]

theorem layerB_belt (hb : HeightBound P) (hG : G ⊆ surface P) (hE : E ⊆ rim P) :
    layerB P G ∩ beltBody P E = layerB P (G ∩ liftRim E) := by
  rw [← layerB_sector P hb hG hE]
  apply upper_inter_belt
  rintro z ⟨v,hv,ht⟩
  exact ((mem_layerB P hb z).mp ⟨v,hG hv,ht⟩).1

theorem mirror_layerA_belt (hG : G ⊆ surface P) (hE : E ⊆ rim P) :
    mirror '' layerA P G ∩ beltBody P E = mirror '' layerA P (G ∩ liftRim E) := by
  rw [mirror_inter_belt,layerA_belt P hG hE]

theorem mirror_layerB_belt (hb : HeightBound P) (hG : G ⊆ surface P) (hE : E ⊆ rim P) :
    mirror '' layerB P G ∩ beltBody P E = mirror '' layerB P (G ∩ liftRim E) := by
  rw [mirror_inter_belt,layerB_belt P hb hG hE]

#print axioms mirror_belt
#print axioms mirror_inter_belt
#print axioms belt_upper
#print axioms layerA_belt
#print axioms layerB_belt
#print axioms mirror_layerA_belt
#print axioms mirror_layerB_belt
end PolyHex.Reflection
