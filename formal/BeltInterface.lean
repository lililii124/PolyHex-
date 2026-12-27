import BeltFaces
import LayerExtreme

/-!
# Layer faces and the boundary trace of a belt cell

The belt meets the two layers along sweeps of their common rim pieces.
On the original surface the outer sweep reaches its endpoint, so the
full outer trace of the belt is exactly the prescribed mirror edge.
-/
namespace PolyHex.Reflection
open Set
variable {ι : Type*} (P : Supports ι) {G : Set Point} {E T : Set Plane}

theorem belt_heights (hne : E.Nonempty) :
    (∃ z ∈ beltBody P E, 0 < z.2) ∧ ∃ z ∈ beltBody P E, z.2 < 0 := by
  obtain ⟨v,hv⟩ := hne
  exact ⟨⟨_,beltPoint_mem P hv 1,half_pos P.pos⟩,
    _,beltPoint_mem P hv 3,div_neg_of_neg_of_pos (neg_lt_zero.mpr P.pos) two_pos⟩

theorem mirror_liftRim (E : Set Plane) : mirror '' liftRim E = liftRim E := by
  have eq : EqOn mirror id (liftRim E) := by
    intro x hx
    exact Prod.ext rfl (show -x.2 = x.2 by rw [hx.2,neg_zero])
  rw [eq.image_eq,image_id]

theorem flat_liftRim_segment (v w : Plane) :
    flat '' liftRim (segment ℝ v w) = segment ℝ (flat (v,0)) (flat (w,0)) := by
  let L := LinearMap.inl ℝ Plane ℝ
  have eq : liftRim (segment ℝ v w) = L '' segment ℝ v w := by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ⟨x.1,hx,Prod.ext rfl hy.symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,rfl⟩
  rw [eq,← image_comp,← convexHull_pair]
  change (flat.toLinearMap.comp L) '' convexHull ℝ {v,w} = _
  rw [LinearMap.image_convexHull,image_insert_eq,image_singleton,convexHull_pair]
  rfl

variable [Fintype ι] [Nonempty ι]

theorem layerA_belt_extreme (hG : G ⊆ surface P) (hE : E ⊆ rim P) (cv : Convex ℝ G)
    (ex : IsExtreme ℝ G (G ∩ liftRim E)) :
    IsExtreme ℝ (layerA P G) (layerA P G ∩ beltBody P E) := by
  rw [layerA_belt P hG hE]
  exact layerA_extreme P hG cv ex

theorem layerB_belt_extreme (hb : HeightBound P) (hG : G ⊆ surface P) (hE : E ⊆ rim P)
    (cv : Convex ℝ G) (ex : IsExtreme ℝ G (G ∩ liftRim E)) :
    IsExtreme ℝ (layerB P G) (layerB P G ∩ beltBody P E) := by
  rw [layerB_belt P hb hG hE]
  exact layerB_extreme P hG cv ex

theorem mirror_layerA_belt_extreme (hG : G ⊆ surface P) (hE : E ⊆ rim P) (cv : Convex ℝ G)
    (ex : IsExtreme ℝ G (G ∩ liftRim E)) :
    IsExtreme ℝ (mirror '' layerA P G) (mirror '' layerA P G ∩ beltBody P E) := by
  rw [mirror_layerA_belt P hG hE]
  exact flip_extreme (layerA_extreme P hG cv ex)

theorem mirror_layerB_belt_extreme (hb : HeightBound P) (hG : G ⊆ surface P)
    (hE : E ⊆ rim P) (cv : Convex ℝ G) (ex : IsExtreme ℝ G (G ∩ liftRim E)) :
    IsExtreme ℝ (mirror '' layerB P G) (mirror '' layerB P G ∩ beltBody P E) := by
  rw [mirror_layerB_belt P hb hG hE]
  exact flip_extreme (layerB_extreme P hG cv ex)

theorem belt_surface (hE : E ⊆ rim P) :
    beltBody P E ∩ surface P = liftRim E := by
  ext z
  constructor
  · rintro ⟨inBelt,hz⟩
    have fixed : ray P.η P.η 1 z = z := by simp [ray]
    have inA : z ∈ layerA P (surface P) :=
      ⟨z,hz,1,⟨by norm_num,le_rfl⟩,fixed⟩
    obtain ⟨v,hv,t,ht,eq⟩ :=
      (layerA_belt P (Subset.refl (surface P)) hE).subset ⟨inA,inBelt⟩
    have pos : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have same := (ray_unique P le_rfl hv.1 hz pos one_pos (eq.trans fixed.symm)).2
    exact same ▸ hv.2
  · rintro ⟨hv,zero⟩
    have eq : beltPoint P z.1 0 = z := by
      change ((1:ℝ) • z.1,(0:ℝ)) = z
      rw [one_smul]
      exact Prod.ext rfl zero.symm
    have base : (z.1,(0:ℝ)) = z := Prod.ext rfl zero.symm
    have hit : (z.1,(0:ℝ)) ∈ surface P := hE hv
    exact ⟨eq ▸ beltPoint_mem P hv 0,base ▸ hit⟩

theorem belt_mirror_surface (hE : E ⊆ rim P) :
    beltBody P E ∩ mirror '' surface P = liftRim E := by
  rw [inter_comm,mirror_inter_belt,inter_comm,belt_surface P hE,mirror_liftRim]

theorem belt_boundary (hE : E ⊆ rim P) :
    beltBody P E ∩ (surface P ∪ mirror '' surface P) = liftRim E := by
  rw [inter_union_distrib_left,belt_surface P hE,belt_mirror_surface P hE,union_self]

theorem belt_injective (hE : E ⊆ rim P) (hT : T ⊆ rim P) (eq : beltBody P E = beltBody P T) :
    E = T := by
  have same : liftRim E = liftRim T := by
    rw [← belt_surface P hE,← belt_surface P hT,eq]
  ext v
  exact ⟨fun hv => (same.subset (show (v,0) ∈ liftRim E from ⟨hv,rfl⟩)).1,
    fun hv => (same.symm.subset (show (v,0) ∈ liftRim T from ⟨hv,rfl⟩)).1⟩

theorem beltHex_boundary {v w : Plane} (h : LinearIndependent ℝ ![v,w])
    (hE : segment ℝ v w ⊆ rim P) :
    (beltHex P h).cell.body ∩ flat '' (surface P ∪ mirror '' surface P) =
      segment ℝ (flat (v,0)) (flat (w,0)) := by
  rw [beltHex_body,← image_inter flat.injective,belt_boundary P hE,flat_liftRim_segment]

#print axioms belt_heights
#print axioms mirror_liftRim
#print axioms flat_liftRim_segment
#print axioms layerA_belt_extreme
#print axioms layerB_belt_extreme
#print axioms mirror_layerA_belt_extreme
#print axioms mirror_layerB_belt_extreme
#print axioms belt_surface
#print axioms belt_mirror_surface
#print axioms belt_boundary
#print axioms belt_injective
#print axioms beltHex_boundary
end PolyHex.Reflection
