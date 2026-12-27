import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith

/-!
  The ray argument of Section 2 in ordinary three-space.
  Visibility is the hypothesis on half-open segments. Boundedness and
  closedness supply a boundary point, and strict visibility rules out a
  second one. No convexity of the solid or of the frontier patches is used.
-/

namespace PolyHex.Cone
noncomputable section
open Set
abbrev X := Fin 3 → ℝ

def ray (z d : X) (t : ℝ) : X := z + t • d

def Visible (S : Set X) (z : X) : Prop :=
  ∀ y ∈ S, ∀ t ∈ Ico (0 : ℝ) 1, (1 - t) • z + t • y ∈ interior S

variable {S F G : Set X} {z d : X} {s t : ℝ}

theorem ray_eq (z y : X) (t : ℝ) :
    ray z (y - z) t = (1 - t) • z + t • y := by
  rw [ray, smul_sub, sub_smul, one_smul, sub_eq_add_neg, sub_eq_add_neg]
  ac_rfl

theorem ray_continuous (z d : X) : Continuous (ray z d) :=
  continuous_const.add (continuous_id.smul continuous_const)

theorem center_interior (hz : z ∈ S) (hv : Visible S z) : z ∈ interior S := by
  simpa only [sub_zero, one_smul, zero_smul, add_zero] using
    hv z hz 0 ⟨le_rfl,zero_lt_one⟩

theorem ray_beyond (hb : Bornology.IsBounded S) (hz : z ∈ S) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ray z d t ∉ S := by
  obtain ⟨R,hR⟩ := hb.subset_ball z
  have hr : 0 < R := by simpa only [Metric.mem_ball, dist_self] using hR hz
  have hn := norm_pos_iff.mpr hd
  have ht := div_pos hr hn
  refine ⟨R / ‖d‖,ht,?_⟩
  intro h
  have hdist := Metric.mem_ball.mp (hR h)
  rw [dist_eq_norm, ray, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
    div_mul_cancel₀ _ hn.ne'] at hdist
  exact (lt_irrefl R) hdist

/-- A connected half-line starting in the interior meets the frontier before
    reaching an exterior point. -/
theorem ray_hits (hc : IsClosed S) (hb : Bornology.IsBounded S)
    (hz : z ∈ S) (hv : Visible S z) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ ray z d t ∈ frontier S := by
  have h0 := center_interior hz hv
  obtain ⟨R,hR,hout⟩ := ray_beyond hb hz hd
  let L := ray z d '' Ici (0 : ℝ)
  have hL : IsPreconnected L := isPreconnected_Ici.image _ (ray_continuous z d).continuousOn
  have hstart : (L ∩ interior S).Nonempty :=
    ⟨z,⟨0,by simp,by simp [ray]⟩,h0⟩
  have hend : (L ∩ Sᶜ).Nonempty := ⟨ray z d R,⟨R,hR.le,rfl⟩,hout⟩
  by_contra hn
  have hcover : L ⊆ interior S ∪ Sᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    by_cases hin : ray z d t ∈ interior S
    · exact Or.inl hin
    · right
      intro hm
      have hp : 0 < t := lt_of_le_of_ne ht (by
        rintro rfl
        exact hin (by simpa [ray] using h0))
      exact hn ⟨t,hp,subset_closure hm,hin⟩
  obtain ⟨x,_,hi,ho⟩ := hL _ _ isOpen_interior hc.isOpen_compl hcover hstart hend
  exact ho (interior_subset hi)

/-- Every parameter strictly below a positive parameter in the solid is interior. -/
theorem before_interior (hv : Visible S z) (hs : 0 ≤ s) (hst : s < t)
    (ht : ray z d t ∈ S) : ray z d s ∈ interior S := by
  have hp := hs.trans_lt hst
  have h := hv _ ht (s/t) ⟨div_nonneg hs hp.le,(div_lt_one hp).mpr hst⟩
  rw [← ray_eq] at h
  simpa only [ray, add_sub_cancel_left, smul_smul, div_mul_cancel₀ s hp.ne'] using h

theorem frontier_last (hv : Visible S z) (hs : 0 ≤ s) (hf : ray z d s ∈ frontier S)
    (ht : ray z d t ∈ S) : t ≤ s :=
  le_of_not_gt fun h => hf.2 (before_interior hv hs h ht)

theorem unique_exit (hc : IsClosed S) (hb : Bornology.IsBounded S)
    (hz : z ∈ S) (hv : Visible S z) (hd : d ≠ 0) :
    ∃! t : ℝ, 0 < t ∧ ray z d t ∈ frontier S := by
  obtain ⟨t,ht,hf⟩ := ray_hits hc hb hz hv hd
  refine ⟨t, ⟨ht,hf⟩, ?_⟩
  rintro s ⟨hs,hg⟩
  exact le_antisymm (frontier_last hv ht.le hf (hc.frontier_subset hg))
    (frontier_last hv hs.le hg (hc.frontier_subset hf))

theorem ray_interval (hc : IsClosed S) (hv : Visible S z)
    (ht : 0 < t) (hf : ray z d t ∈ frontier S) (hs : 0 ≤ s) :
    (ray z d s ∈ S ↔ s ≤ t) ∧ (ray z d s ∈ interior S ↔ s < t) := by
  have h := hc.frontier_subset hf
  refine ⟨⟨frontier_last hv ht.le hf, ?_⟩,⟨?_, fun hst => before_interior hv hs hst h⟩⟩
  · intro hst
    rcases hst.eq_or_lt with rfl|hlt
    · exact h
    · exact interior_subset (before_interior hv hs hlt h)
  · intro hi
    exact lt_of_le_of_ne (frontier_last hv ht.le hf (interior_subset hi))
      (fun he => hf.2 (he ▸ hi))

/-- Include the apex even for an empty patch. This convention records contacts
    at the apex of cones over disjoint frontier patches. -/
def cone (z : X) (F : Set X) : Set X := insert z (⋃ y ∈ F, segment ℝ z y)

theorem apex (z : X) (F : Set X) : z ∈ cone z F := mem_insert _ _

theorem cone_empty (z : X) : cone z ∅ = {z} := by
  simp [cone]

theorem cone_mono (h : F ⊆ G) : cone z F ⊆ cone z G := by
  apply insert_subset_insert
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨y,h hy,he⟩

theorem cone_hull (z : X) (h : Convex ℝ F) :
    cone z F = convexHull ℝ (insert z F) := by
  rcases F.eq_empty_or_nonempty with rfl|hne
  · rw [cone_empty]
    simp
  · rw [cone, convexHull_insert hne, h.convexHull_eq, convexJoin_singleton_left]
    exact insert_eq_of_mem (mem_iUnion₂.mpr
      ⟨hne.choose,hne.choose_spec,left_mem_segment ℝ _ _⟩)

theorem cone_compact (z : X) (h : IsCompact F) : IsCompact (cone z F) := by
  let f : X × ℝ → X := fun p => ray z (p.1 - z) p.2
  have hc : Continuous f :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have he : (⋃ y ∈ F, segment ℝ z y) = f '' (F ×ˢ Icc 0 1) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp hx
      rw [segment_eq_image'] at hm
      obtain ⟨t,ht,hxt⟩ := hm
      exact ⟨(y,t),⟨hy,ht⟩,hxt⟩
    · rintro ⟨⟨y,t⟩,⟨hy,ht⟩,rfl⟩
      apply mem_iUnion₂.mpr
      refine ⟨y,hy,?_⟩
      rw [segment_eq_image']
      exact ⟨t,ht,rfl⟩
  rw [cone,he]
  exact ((h.prod isCompact_Icc).image hc).insert z

theorem cone_closed (z : X) (hb : Bornology.IsBounded S) (hc : IsClosed S)
    (hF : F ⊆ frontier S) (hf : IsClosed F) : IsClosed (cone z F) :=
  (cone_compact z ((Metric.isCompact_of_isClosed_isBounded hc hb).of_isClosed_subset
    hf (hF.trans hc.frontier_subset))).isClosed

private theorem recover {x y : X} (ht : 0 < t) (h : ray z (y - z) t = x) :
    ray z (x - z) t⁻¹ = y := by
  rw [← h, ray, ray, add_sub_cancel_left, inv_smul_smul₀ ht.ne', add_sub_cancel]

/-- Away from the apex, membership in a cone is equivalent to a point of
    its base on the same ray at parameter at least one. -/
theorem mem_cone {x : X} (hx : x ≠ z) :
    x ∈ cone z F ↔ ∃ t : ℝ, 1 ≤ t ∧ ray z (x - z) t ∈ F := by
  constructor
  · intro h
    obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp ((mem_insert_iff.mp h).resolve_left hx)
    rw [segment_eq_image'] at hm
    obtain ⟨u,⟨hu,h1⟩,he⟩ := hm
    have hp : 0 < u := lt_of_le_of_ne hu (by
      rintro rfl
      exact hx (by simpa only [zero_smul,add_zero] using he.symm))
    refine ⟨u⁻¹,(one_le_inv₀ hp).mpr h1,?_⟩
    rw [recover hp (show ray z (y - z) u = x from he)]
    exact hy
  · rintro ⟨u,h1,hy⟩
    have hp := zero_lt_one.trans_le h1
    apply mem_insert_iff.mpr
    right
    refine mem_iUnion₂.mpr ⟨_,hy,?_⟩
    rw [segment_eq_image']
    exact ⟨u⁻¹, ⟨(inv_pos.mpr hp).le,(inv_le_one₀ hp).mpr h1⟩,recover hp rfl⟩

private theorem unit_ray (z x : X) : ray z (x - z) 1 = x := by
  rw [ray, one_smul, add_sub_cancel]

theorem cone_frontier (hc : IsClosed S) (hb : Bornology.IsBounded S)
    (hz : z ∈ S) (hv : Visible S z) : cone z (frontier S) = S := by
  ext x
  by_cases h : x = z
  · subst x
    exact iff_of_true (apex _ _) hz
  rw [mem_cone h]
  constructor
  · rintro ⟨t,h1,hf⟩
    have hm := (ray_interval hc hv (zero_lt_one.trans_le h1) hf zero_le_one).1.mpr h1
    rwa [unit_ray] at hm
  · intro hx
    obtain ⟨t,ht,hf⟩ := ray_hits hc hb hz hv (sub_ne_zero.mpr h)
    exact ⟨t,frontier_last hv ht.le hf (by rw [unit_ray]; exact hx),hf⟩

theorem cone_trace (hc : IsClosed S) (hz : z ∈ S) (hv : Visible S z)
    (hF : F ⊆ frontier S) : cone z F ∩ frontier S = F := by
  ext x
  constructor
  · rintro ⟨h,hx⟩
    have hne : x ≠ z := fun e => hx.2 (e.symm ▸ center_interior hz hv)
    obtain ⟨t,h1,hy⟩ := (mem_cone hne).mp h
    have hx' : ray z (x - z) 1 ∈ frontier S := by rw [unit_ray]; exact hx
    have ht := frontier_last hv zero_le_one hx' (hc.frontier_subset (hF hy))
    rwa [le_antisymm ht h1, unit_ray] at hy
  · intro hx
    exact ⟨mem_insert_iff.mpr (.inr (mem_iUnion₂.mpr ⟨x,hx,right_mem_segment ℝ _ _⟩)),hF hx⟩

theorem cone_inter (hc : IsClosed S) (hv : Visible S z)
    (hF : F ⊆ frontier S) (hG : G ⊆ frontier S) :
    cone z F ∩ cone z G = cone z (F ∩ G) := by
  apply Subset.antisymm _ (subset_inter (cone_mono inter_subset_left) (cone_mono inter_subset_right))
  rintro x ⟨hf,hg⟩
  by_cases hx : x = z
  · exact hx.symm ▸ apex _ _
  obtain ⟨s,hs,h₁⟩ := (mem_cone hx).mp hf
  obtain ⟨t,ht,h₂⟩ := (mem_cone hx).mp hg
  have hst := frontier_last hv (zero_le_one.trans ht) (hG h₂) (hc.frontier_subset (hF h₁))
  have hts := frontier_last hv (zero_le_one.trans hs) (hF h₁) (hc.frontier_subset (hG h₂))
  exact (mem_cone hx).mpr ⟨s,hs,h₁,(le_antisymm hts hst) ▸ h₂⟩

theorem apex_only (hc : IsClosed S) (hv : Visible S z)
    (hF : F ⊆ frontier S) (hG : G ⊆ frontier S) (hd : Disjoint F G) :
    cone z F ∩ cone z G = {z} := by
  rw [cone_inter hc hv hF hG, disjoint_iff_inter_eq_empty.mp hd, cone_empty]

/-- No nonemptiness assumption on the index type is needed. One ray supplies
    a boundary point and hence an index containing the apex in its cone. -/
theorem cover {ι : Type*} (faces : ι → Set X) (hc : IsClosed S)
    (hb : Bornology.IsBounded S) (hz : z ∈ S) (hv : Visible S z)
    (h : (⋃ i, faces i) = frontier S) : (⋃ i, cone z (faces i)) = S := by
  have sub (i : ι) : faces i ⊆ frontier S := h ▸ subset_iUnion faces i
  have he := cone_frontier hc hb hz hv
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    rw [← he]
    exact cone_mono (sub i) hi
  · intro x hx
    by_cases hne : x = z
    · subst x
      obtain ⟨t,_,ht⟩ := ray_hits hc hb hz hv (one_ne_zero : (1 : X) ≠ 0)
      rw [← h] at ht
      obtain ⟨i,_⟩ := mem_iUnion.mp ht
      exact mem_iUnion.mpr ⟨i,apex _ _⟩
    · rw [← he] at hx
      obtain ⟨t,ht,hy⟩ := (mem_cone hne).mp hx
      rw [← h] at hy
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      exact mem_iUnion.mpr ⟨i,(mem_cone hne).mpr ⟨t,ht,hi⟩⟩

/-- For closed convex frontier patches, all resulting convex hulls are closed.
    Their traces are the original patches and their intersections are exactly
    the hulls of the common pieces together with the apex. -/
theorem convex_coning {ι : Type*} (faces : ι → Set X) (hc : IsClosed S)
    (hb : Bornology.IsBounded S) (hz : z ∈ S) (hv : Visible S z)
    (h : (⋃ i, faces i) = frontier S)
    (hclosed : ∀ i, IsClosed (faces i)) (hconv : ∀ i, Convex ℝ (faces i)) :
    let C := fun i => convexHull ℝ (insert z (faces i))
    (⋃ i, C i) = S ∧ (∀ i, IsClosed (C i)) ∧
      (∀ i, C i ∩ frontier S = faces i) ∧
      ∀ i j, C i ∩ C j = convexHull ℝ (insert z (faces i ∩ faces j)) := by
  have sub (i : ι) : faces i ⊆ frontier S := h ▸ subset_iUnion faces i
  have eq (i : ι) := (cone_hull z (hconv i)).symm
  dsimp only
  simp_rw [eq]
  exact ⟨cover faces hc hb hz hv h, fun i => cone_closed z hb hc (sub i) (hclosed i),
    fun i => cone_trace hc hz hv (sub i), fun i j =>
      (cone_inter hc hv (sub i) (sub j)).trans (cone_hull z ((hconv i).inter (hconv j)))⟩

#print axioms ray_eq
#print axioms ray_continuous
#print axioms center_interior
#print axioms ray_beyond
#print axioms ray_hits
#print axioms before_interior
#print axioms frontier_last
#print axioms unique_exit
#print axioms ray_interval
#print axioms cone_hull
#print axioms cone_compact
#print axioms cone_closed
#print axioms mem_cone
#print axioms cone_frontier
#print axioms cone_trace
#print axioms cone_inter
#print axioms apex_only
#print axioms cover
#print axioms convex_coning

end
end PolyHex.Cone
