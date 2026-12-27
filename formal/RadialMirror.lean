import RadialHull

/-!
# Contacts of opposite reflection layers

Two upper cells on opposite sides after reflection can meet only on
the mirror. Their intersection there is the trace of their original
intersection. Only the outer endpoint of a first-layer ray and the
inner endpoint of a second-layer ray can have height zero.
-/
namespace PolyHex.Reflection
open Set
noncomputable section

variable {ι : Type*} (P : Supports ι) {G H : Set Point}

theorem upper_mirror_inter (hg : ∀ v ∈ G, 0 ≤ v.2) (hh : ∀ v ∈ H, 0 ≤ v.2) :
    G ∩ mirror '' H = G ∩ H ∩ {v : Point | v.2 = 0} := by
  ext z
  constructor
  · rintro ⟨hz,w,hw,rfl⟩
    have eq : w.2 = 0 := le_antisymm (neg_nonneg.mp (hg _ hz)) (hh w hw)
    have fix : mirror w = w := Prod.ext rfl (show -w.2 = w.2 by rw [eq,neg_zero])
    rw [fix] at hz ⊢
    exact ⟨⟨hz,hw⟩,eq⟩
  · rintro ⟨⟨hz,hw⟩,eq⟩
    change z.2 = 0 at eq
    exact ⟨hz,z,hw,Prod.ext rfl (show -z.2 = z.2 by rw [eq,neg_zero])⟩

theorem layerA_upper (hG : G ⊆ surface P) : ∀ z ∈ layerA P G, 0 ≤ z.2 := by
  rintro _ ⟨v,hv,k,hk,rfl⟩
  have pos : 0 ≤ k := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hk.1
  change 0 ≤ P.η + k * (v.2 - P.η)
  linarith only [mul_nonneg pos (hG hv).1.1,mul_le_mul_of_nonneg_right hk.2 P.pos.le]

theorem layerB_upper (hG : G ⊆ surface P) : ∀ z ∈ layerB P G, 0 ≤ z.2 := by
  rintro _ ⟨v,hv,k,hk,rfl⟩
  have pos : 0 < 3 * P.η + v.2 := by linarith only [P.pos,(hG hv).1.1]
  have lo : P.η ≤ k * (3 * P.η + v.2) := (div_le_iff₀ pos).mp hk.1
  change 0 ≤ -P.η + k * (v.2 - -3 * P.η)
  linarith only [lo]

theorem layerA_trace (hG : G ⊆ surface P) :
    layerA P G ∩ {v : Point | v.2 = 0} = G ∩ {v : Point | v.2 = 0} := by
  ext z
  constructor
  · rintro ⟨⟨v,hv,k,hk,rfl⟩,zero⟩
    change P.η + k * (v.2 - P.η) = 0 at zero
    have pos : 0 ≤ k := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hk.1
    have one : k = 1 := by
      by_contra ne
      have lt := mul_lt_mul_of_pos_right (lt_of_le_of_ne hk.2 ne) P.pos
      linarith only [lt,zero,mul_nonneg pos (hG hv).1.1]
    refine ⟨?_,zero⟩
    simpa [ray,one] using hv
  · rintro ⟨hz,zero⟩
    exact ⟨⟨z,hz,1,⟨by norm_num,le_rfl⟩,by simp [ray]⟩,zero⟩

theorem layerB_trace (hG : G ⊆ surface P) :
    layerB P G ∩ {v : Point | v.2 = 0} = (fun v => (r P v,(0 : ℝ))) '' G := by
  ext z
  constructor
  · rintro ⟨⟨v,hv,k,_,rfl⟩,zero⟩
    change -P.η + k * (v.2 - -3 * P.η) = 0 at zero
    have pos : 0 < 3 * P.η + v.2 := by linarith only [P.pos,(hG hv).1.1]
    have eq : k = k₀ P v := (eq_div_iff pos.ne').mpr (by linarith only [zero])
    rw [eq]
    exact ⟨v,hv,(r_eq P (hG hv).1.1).symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact ⟨⟨v,hv,k₀ P v,⟨le_rfl,by linarith only [(radial_ratio P (hG hv).1.1).2]⟩,
      r_eq P (hG hv).1.1⟩,rfl⟩

theorem q_above {v : Point} (hv : v ∈ surface P) : 0 < (q P v).2 := by
  rw [(q_eq P v).1]
  exact div_pos (add_pos_of_nonneg_of_pos hv.1.1 P.pos) two_pos

private theorem q_trace (hG : G ⊆ surface P) :
    q P '' G ∩ {v : Point | v.2 = 0} = ∅ := by
  ext z
  simp only [mem_empty_iff_false,iff_false]
  rintro ⟨⟨v,hv,rfl⟩,zero⟩
  exact (q_above P (hG hv)).ne' zero

variable [Fintype ι] [Nonempty ι] (hG : G ⊆ surface P) (hH : H ⊆ surface P)
include hG hH

theorem layerA_mirrorA :
    layerA P G ∩ mirror '' layerA P H = G ∩ H ∩ {v : Point | v.2 = 0} := by
  rw [upper_mirror_inter (layerA_upper P hG) (layerA_upper P hH),layerA_inter P hG hH,
    layerA_trace P (inter_subset_left.trans hG)]

theorem layerB_mirrorB :
    layerB P G ∩ mirror '' layerB P H = (fun v => (r P v,(0 : ℝ))) '' (G ∩ H) := by
  rw [upper_mirror_inter (layerB_upper P hG) (layerB_upper P hH),layerB_inter P hG hH,
    layerB_trace P (inter_subset_left.trans hG)]

theorem layerA_mirrorB : layerA P G ∩ mirror '' layerB P H = ∅ := by
  rw [upper_mirror_inter (layerA_upper P hG) (layerB_upper P hH),cross_inter P hG hH,
    q_trace P (inter_subset_left.trans hG)]

theorem layerB_mirrorA : layerB P G ∩ mirror '' layerA P H = ∅ := by
  rw [upper_mirror_inter (layerB_upper P hG) (layerA_upper P hH),inter_comm (layerB P G),
    cross_inter P hH hG,q_trace P (inter_subset_left.trans hH)]

theorem mirrorA_layerA :
    mirror '' layerA P G ∩ layerA P H = G ∩ H ∩ {v : Point | v.2 = 0} := by
  rw [inter_comm,layerA_mirrorA P hH hG,inter_comm H G]

theorem mirrorB_layerB :
    mirror '' layerB P G ∩ layerB P H = (fun v => (r P v,(0 : ℝ))) '' (G ∩ H) := by
  rw [inter_comm,layerB_mirrorB P hH hG,inter_comm H G]

theorem mirrorA_layerB : mirror '' layerA P G ∩ layerB P H = ∅ := by
  rw [inter_comm,layerB_mirrorA P hH hG]

theorem mirrorB_layerA : mirror '' layerB P G ∩ layerA P H = ∅ := by
  rw [inter_comm,layerA_mirrorB P hH hG]

#print axioms upper_mirror_inter
#print axioms layerA_upper
#print axioms layerB_upper
#print axioms layerA_trace
#print axioms layerB_trace
#print axioms q_above
#print axioms layerA_mirrorA
#print axioms layerB_mirrorB
#print axioms layerA_mirrorB
#print axioms layerB_mirrorA
#print axioms mirrorA_layerA
#print axioms mirrorB_layerB
#print axioms mirrorA_layerB
#print axioms mirrorB_layerA

end
end PolyHex.Reflection
