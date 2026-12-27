import LayerHull

/-! Sweeps preserve all extreme subsets of a convex surface piece. -/
namespace PolyHex.Reflection
open Set
variable {ι : Type*} [Fintype ι] [Nonempty ι] (P : Supports ι) {G H : Set Point}

theorem sweep_extreme {d e : ℝ} {I : Point → Set ℝ}
    (hd : d ≤ P.η) (surf : G ⊆ surface P) (cv : Convex ℝ G)
    (pos : ∀ v ∈ G, ∀ k ∈ I v, 0 < k) (face : IsExtreme ℝ G H) :
    IsExtreme ℝ (sweep d e I G) (sweep d e I H) := by
  constructor
  · rintro _ ⟨v,hv,k,hk,rfl⟩
    exact ⟨v,face.1 hv,k,hk,rfl⟩
  rintro _ ⟨v,hv,k,hk,rfl⟩ _ ⟨w,hw,l,hl,rfl⟩ z hz ⟨a,b,ha,hb,tot,rfl⟩
  obtain ⟨u,hu,j,hj,eq⟩ := hz
  have ak := mul_pos ha (pos v hv k hk)
  have bl := mul_pos hb (pos w hw l hl)
  have sum := add_pos ak bl
  have pa := div_pos ak sum
  have pb := div_pos bl sum
  have weights : a*k/(a*k+b*l)+b*l/(a*k+b*l) = 1 := by rw [← add_div,div_self sum.ne']
  have base := cv hv hw pa.le pb.le weights
  have combined := mix_ray d e k l v w tot sum.ne'
  have same := (ray_unique P hd (surf base) (surf (face.1 hu))
    sum (pos u (face.1 hu) j hj) (combined.trans eq.symm)).2
  obtain ⟨memv,memw⟩ := face.2 hv hw hu ⟨_,_,pa,pb,weights,same⟩
  exact ⟨⟨v,memv,k,hk,rfl⟩,⟨w,memw,l,hl,rfl⟩⟩

theorem layerA_extreme (surf : G ⊆ surface P) (cv : Convex ℝ G)
    (face : IsExtreme ℝ G H) : IsExtreme ℝ (layerA P G) (layerA P H) :=
  sweep_extreme P le_rfl surf cv (fun _ _ _ hk => lt_of_lt_of_le (by norm_num) hk.1) face

theorem layerB_extreme (surf : G ⊆ surface P) (cv : Convex ℝ G)
    (face : IsExtreme ℝ G H) : IsExtreme ℝ (layerB P G) (layerB P H) := by
  refine sweep_extreme P (by linarith only [P.pos]) surf cv ?_ face
  intro v hv k hk
  exact lt_of_lt_of_le (div_pos P.pos (by linarith only [P.pos,(surf hv).1.1] :
    (0 : ℝ) < 3*P.η+v.2)) hk.1

theorem layerA_contact (g : G ⊆ surface P) (h : H ⊆ surface P)
    (cv : Convex ℝ G) (face : IsExtreme ℝ G (G ∩ H)) :
    IsExtreme ℝ (layerA P G) (layerA P G ∩ layerA P H) := by
  rw [layerA_inter P g h]
  exact layerA_extreme P g cv face

theorem layerB_contact (g : G ⊆ surface P) (h : H ⊆ surface P)
    (cv : Convex ℝ G) (face : IsExtreme ℝ G (G ∩ H)) :
    IsExtreme ℝ (layerB P G) (layerB P G ∩ layerB P H) := by
  rw [layerB_inter P g h]
  exact layerB_extreme P g cv face

#print axioms sweep_extreme
#print axioms layerA_extreme
#print axioms layerB_extreme
#print axioms layerA_contact
#print axioms layerB_contact
end PolyHex.Reflection
