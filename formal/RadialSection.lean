import RadialDistinct
import LayerExtreme
import BeltContact

/-!
# Extreme contacts at a common section and across the mirror

The scale of a convex combination on two rays is the weighted mean
of their scales. A common endpoint of the scale intervals is attained
in an open segment only when both scales are that endpoint.
-/
namespace PolyHex.Reflection
open Set
noncomputable section

variable {G H : Set Point}

private theorem weighted_zero {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (eq : a * x + b * y = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨u,v⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg ha.le hx) (mul_nonneg hb.le hy)).mp eq
  exact ⟨(mul_eq_zero.mp u).resolve_left ha.ne',(mul_eq_zero.mp v).resolve_left hb.ne'⟩

theorem upper_zero_extreme (hg : ∀ v ∈ G, 0 ≤ v.2) :
    IsExtreme ℝ G (G ∩ {v : Point | v.2 = 0}) := by
  refine ⟨inter_subset_left,?_⟩
  rintro x hx y hy _ ⟨_,hz⟩ ⟨a,b,ha,hb,_,rfl⟩
  have zero := weighted_zero ha hb (hg x hx) (hg y hy) hz
  exact ⟨⟨hx,zero.1⟩,hy,zero.2⟩

theorem upper_mirror_extreme (hg : ∀ v ∈ G, 0 ≤ v.2) (hh : ∀ v ∈ H, 0 ≤ v.2)
    (ex : IsExtreme ℝ G (G ∩ H)) : IsExtreme ℝ G (G ∩ mirror '' H) := by
  rw [upper_mirror_inter hg hh]
  exact ex.trans (upper_zero_extreme (fun v hv => hg v hv.1))

theorem mirror_mirror_extreme (ex : IsExtreme ℝ G (G ∩ H)) :
    IsExtreme ℝ (mirror '' G) (mirror '' G ∩ mirror '' H) := by
  rw [← image_inter (show Function.Injective mirror from flip.injective)]
  exact flip_extreme ex

theorem mirror_upper_extreme (hg : ∀ v ∈ G, 0 ≤ v.2) (hh : ∀ v ∈ H, 0 ≤ v.2)
    (ex : IsExtreme ℝ G (G ∩ H)) :
    IsExtreme ℝ (mirror '' G) (mirror '' G ∩ H) := by
  have tr := mirror_mirror_extreme (upper_mirror_extreme hg hh ex)
  have invol : (fun v => mirror (mirror v)) = id := by
    funext v
    simp [mirror]
  rw [image_image,invol,image_id] at tr
  exact tr

private theorem endpoint_weight {a b k l t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (tot : a + b = 1) (eq : a * k + b * l = t)
    (edge : t ≤ k ∧ t ≤ l ∨ k ≤ t ∧ l ≤ t) : k = t ∧ l = t := by
  rcases edge with ⟨hk,hl⟩|⟨hk,hl⟩
  · obtain ⟨u,v⟩ := weighted_zero ha hb (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
      (by linear_combination eq - t * tot)
    exact ⟨sub_eq_zero.mp u,sub_eq_zero.mp v⟩
  · obtain ⟨u,v⟩ := weighted_zero ha hb (sub_nonneg.mpr hk) (sub_nonneg.mpr hl)
      (by linear_combination t * tot - eq)
    exact ⟨(sub_eq_zero.mp u).symm,(sub_eq_zero.mp v).symm⟩

variable {ι : Type*} [Fintype ι] [Nonempty ι] (P : Supports ι)

theorem sweep_section_extreme {d e t : ℝ} {I : Point → Set ℝ}
    (sg : G ⊆ surface P) (cv : Convex ℝ G) (ex : IsExtreme ℝ G H)
    (hd : d ≤ P.η) (pos : ∀ v ∈ G, ∀ k ∈ I v, 0 < k)
    (mem : ∀ v ∈ G, t ∈ I v)
    (edge : (∀ v ∈ G, ∀ k ∈ I v, t ≤ k) ∨ (∀ v ∈ G, ∀ k ∈ I v, k ≤ t)) :
    IsExtreme ℝ (sweep d e I G) (ray d e t '' H) := by
  constructor
  · rintro _ ⟨v,hv,rfl⟩
    exact ⟨v,ex.1 hv,t,mem v (ex.1 hv),rfl⟩
  rintro _ ⟨v,hv,k,hk,rfl⟩ _ ⟨w,hw,l,hl,rfl⟩ _ ⟨u,hu,rfl⟩ ⟨a,b,ha,hb,tot,eq⟩
  have ak := mul_pos ha (pos v hv k hk)
  have bl := mul_pos hb (pos w hw l hl)
  have sum := add_pos ak bl
  have pa := div_pos ak sum
  have pb := div_pos bl sum
  have weights : a*k/(a*k+b*l)+b*l/(a*k+b*l) = 1 := by rw [← add_div,div_self sum.ne']
  have base := cv hv hw pa.le pb.le weights
  have same := ray_unique P hd (sg base) (sg (ex.1 hu)) sum
    (pos u (ex.1 hu) t (mem u (ex.1 hu))) ((mix_ray d e k l v w tot sum.ne').trans eq)
  obtain ⟨ev,ew⟩ := ex.2 hv hw hu ⟨_,_,pa,pb,weights,same.2⟩
  obtain ⟨ek,el⟩ := endpoint_weight ha hb tot same.1
    (edge.imp (fun lo => ⟨lo v hv k hk,lo w hw l hl⟩)
      (fun hi => ⟨hi v hv k hk,hi w hw l hl⟩))
  subst k
  subst l
  exact ⟨mem_image_of_mem _ ev,mem_image_of_mem _ ew⟩

theorem layerA_cross (sg : G ⊆ surface P) (sh : H ⊆ surface P)
    (cv : Convex ℝ G) (ex : IsExtreme ℝ G (G ∩ H)) :
    IsExtreme ℝ (layerA P G) (layerA P G ∩ layerB P H) := by
  rw [cross_inter P sg sh]
  exact sweep_section_extreme P (I := fun _ => Icc (1/2) 1) (t := 1/2) sg cv ex le_rfl
    (fun _ _ _ hk => lt_of_lt_of_le (by norm_num) hk.1)
    (fun _ _ => ⟨le_rfl,by norm_num⟩) (.inl (fun _ _ _ hk => hk.1))

theorem layerB_cross (sg : G ⊆ surface P) (sh : H ⊆ surface P)
    (cv : Convex ℝ G) (ex : IsExtreme ℝ G (G ∩ H)) :
    IsExtreme ℝ (layerB P G) (layerB P G ∩ layerA P H) := by
  have rel : q P = ray (-3 * P.η) (-P.η) (1/2) := funext (fun v => (q_eq P v).2)
  rw [inter_comm,cross_inter P sh sg,inter_comm H G,rel]
  refine sweep_section_extreme P (I := fun v => Icc (k₀ P v) (1/2)) sg cv ex
    (by linarith only [P.pos]) ?_ ?_ (.inr (fun _ _ _ hk => hk.2))
  · exact fun v hv _ hk => lt_of_lt_of_le
      (div_pos P.pos (by linarith only [P.pos,(sg hv).1.1] : 0 < 3 * P.η + v.2)) hk.1
  · exact fun v hv => ⟨by linarith only [(radial_ratio P (sg hv).1.1).2],le_rfl⟩

#print axioms upper_zero_extreme
#print axioms upper_mirror_extreme
#print axioms mirror_mirror_extreme
#print axioms mirror_upper_extreme
#print axioms sweep_section_extreme
#print axioms layerA_cross
#print axioms layerB_cross

end
end PolyHex.Reflection
