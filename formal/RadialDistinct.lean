import RadialMirror

/-!
# Recovery of surface pieces and distinction of layer cells

The original support endpoint recovers the base of the first layer.
Testing the intermediate section recovers the base of the second.
Every nonempty patch has an intermediate point strictly above the mirror.
-/
namespace PolyHex.Reflection
open Set
noncomputable section

variable {ι : Type*} (P : Supports ι) {G H : Set Point}

theorem q_mem_layers (hG : G ⊆ surface P) {v : Point} (hv : v ∈ G) :
    q P v ∈ layerA P G ∩ layerB P G := by
  refine ⟨⟨v,hv,1/2,⟨le_rfl,by norm_num⟩,rfl⟩,v,hv,1/2,⟨?_,le_rfl⟩,(q_eq P v).2.symm⟩
  linarith only [(radial_ratio P (hG hv).1.1).2]

theorem layerA_positive (hG : G ⊆ surface P) (ne : G.Nonempty) :
    ∃ z ∈ layerA P G, 0 < z.2 := by
  obtain ⟨v,hv⟩ := ne
  exact ⟨q P v,(q_mem_layers P hG hv).1,q_above P (hG hv)⟩

theorem layerB_positive (hG : G ⊆ surface P) (ne : G.Nonempty) :
    ∃ z ∈ layerB P G, 0 < z.2 := by
  obtain ⟨v,hv⟩ := ne
  exact ⟨q P v,(q_mem_layers P hG hv).2,q_above P (hG hv)⟩

theorem positive_ne_mirror (pos : ∃ z ∈ G, 0 < z.2) (up : ∀ z ∈ H, 0 ≤ z.2) :
    G ≠ mirror '' H := by
  intro eq
  obtain ⟨z,hz,hpos⟩ := pos
  rw [eq] at hz
  obtain ⟨w,hw,rfl⟩ := hz
  exact (neg_nonpos.mpr (up _ hw)).not_lt hpos

theorem mirror_image_inj : mirror '' G = mirror '' H ↔ G = H :=
  flip.injective.image_injective.eq_iff

section Opposite
variable (hG : G ⊆ surface P) (hH : H ⊆ surface P) (ne : G.Nonempty)
include hG hH ne

theorem layerA_ne_mirrorA : layerA P G ≠ mirror '' layerA P H :=
  positive_ne_mirror (layerA_positive P hG ne) (layerA_upper P hH)

theorem layerA_ne_mirrorB : layerA P G ≠ mirror '' layerB P H :=
  positive_ne_mirror (layerA_positive P hG ne) (layerB_upper P hH)

theorem layerB_ne_mirrorA : layerB P G ≠ mirror '' layerA P H :=
  positive_ne_mirror (layerB_positive P hG ne) (layerA_upper P hH)

theorem layerB_ne_mirrorB : layerB P G ≠ mirror '' layerB P H :=
  positive_ne_mirror (layerB_positive P hG ne) (layerB_upper P hH)

end Opposite

private theorem first_endpoint (v : Point) : ray P.η P.η 1 v = v := by
  simp [ray]

variable [Fintype ι] [Nonempty ι]

theorem layerA_recover (hG : G ⊆ surface P) {v : Point} (hv : v ∈ surface P) :
    v ∈ layerA P G ↔ v ∈ G := by
  constructor
  · rintro ⟨w,hw,k,hk,eq⟩
    have pos : 0 < k := lt_of_lt_of_le (by norm_num) hk.1
    have same := (ray_unique P le_rfl (hG hw) hv pos one_pos
      (eq.trans (first_endpoint P v).symm)).2
    exact same ▸ hw
  · exact fun h => ⟨v,h,1,⟨by norm_num,le_rfl⟩,first_endpoint P v⟩

theorem layerB_recover (hG : G ⊆ surface P) {v : Point} (hv : v ∈ surface P) :
    q P v ∈ layerB P G ↔ v ∈ G := by
  constructor
  · rintro ⟨w,hw,k,hk,eq⟩
    have pos : 0 < k := lt_of_lt_of_le
      (div_pos P.pos (by linarith only [P.pos,(hG hw).1.1] : 0 < 3 * P.η + w.2)) hk.1
    have same := (ray_unique P (by linarith only [P.pos]) (hG hw) hv pos
      (by norm_num : (0 : ℝ) < 1/2) (eq.trans (q_eq P v).2)).2
    exact same ▸ hw
  · exact fun h => (q_mem_layers P hG h).2

theorem surface_not_layerB (hG : G ⊆ surface P) {v : Point} (hv : v ∈ surface P) :
    v ∉ layerB P G := by
  intro h
  have mem : v ∈ layerA P (surface P) ∩ layerB P G :=
    ⟨(layerA_recover P (Subset.refl _) hv).mpr hv,h⟩
  rw [cross_inter P (Subset.refl _) hG] at mem
  obtain ⟨w,hw,eq⟩ := mem
  have impossible := (ray_unique P le_rfl hw.1 hv (by norm_num : (0 : ℝ) < 1/2)
    one_pos (show ray P.η P.η (1/2) w = ray P.η P.η 1 v from
      eq.trans (first_endpoint P v).symm)).1
  norm_num at impossible

variable (hG : G ⊆ surface P) (hH : H ⊆ surface P)
include hG hH

theorem layerA_inj : layerA P G = layerA P H ↔ G = H := by
  refine ⟨fun eq => Subset.antisymm ?_ ?_,congrArg (layerA P)⟩
  · intro v hv
    rw [← layerA_recover P hH (hG hv),← eq,layerA_recover P hG (hG hv)]
    exact hv
  · intro v hv
    rw [← layerA_recover P hG (hH hv),eq,layerA_recover P hH (hH hv)]
    exact hv

theorem layerB_inj : layerB P G = layerB P H ↔ G = H := by
  refine ⟨fun eq => Subset.antisymm ?_ ?_,congrArg (layerB P)⟩
  · intro v hv
    rw [← layerB_recover P hH (hG hv),← eq,layerB_recover P hG (hG hv)]
    exact hv
  · intro v hv
    rw [← layerB_recover P hG (hH hv),eq,layerB_recover P hH (hH hv)]
    exact hv

theorem mirrorA_inj : mirror '' layerA P G = mirror '' layerA P H ↔ G = H :=
  mirror_image_inj.trans (layerA_inj P hG hH)

theorem mirrorB_inj : mirror '' layerB P G = mirror '' layerB P H ↔ G = H :=
  mirror_image_inj.trans (layerB_inj P hG hH)

theorem layerA_ne_B (ne : G.Nonempty) : layerA P G ≠ layerB P H := by
  intro eq
  obtain ⟨v,hv⟩ := ne
  apply surface_not_layerB P hH (hG hv)
  rw [← eq,layerA_recover P hG (hG hv)]
  exact hv

theorem mirrorA_ne_mirrorB (ne : G.Nonempty) :
    mirror '' layerA P G ≠ mirror '' layerB P H :=
  fun eq => layerA_ne_B P hG hH ne (mirror_image_inj.mp eq)

#print axioms q_mem_layers
#print axioms layerA_positive
#print axioms layerB_positive
#print axioms positive_ne_mirror
#print axioms mirror_image_inj
#print axioms layerA_ne_mirrorA
#print axioms layerA_ne_mirrorB
#print axioms layerB_ne_mirrorA
#print axioms layerB_ne_mirrorB
#print axioms layerA_recover
#print axioms layerB_recover
#print axioms surface_not_layerB
#print axioms layerA_inj
#print axioms layerB_inj
#print axioms mirrorA_inj
#print axioms mirrorB_inj
#print axioms layerA_ne_B
#print axioms mirrorA_ne_mirrorB

end
end PolyHex.Reflection
