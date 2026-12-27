import Cone
import Mathlib.Tactic.Ring

/-!
  Visibility in a possibly nonconvex solid (§2). A boundary contact can be
  advanced a little towards the candidate center if the solid locally contains
  the inward side of the active planes. This need only be checked on rays from
  a dense set of regular endpoints. A second theorem instead permits a direct
  local check at all boundary points, including edges and vertices.
-/

namespace PolyHex.Visibility

noncomputable section
open Set
open Cone (X Visible)

variable {S U W : Set X} {z b y : X}

def point (y z : X) (t : ℝ) : X := (1 - t) • y + t • z

/-- Arbitrarily short positive steps towards z are possible from b. -/
def Inward (S : Set X) (z b : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ u ∈ Ioo (0 : ℝ) ε, point b z u ∈ S

/-- Near b it is enough for S to contain the common strict inward sector.
    Equality to an intersection of half-spaces would exclude reflex corners. -/
def Sector (S : Set X) (z b : X) : Prop :=
  ∃ (U : Set X) (A : Set (X →ₗ[ℝ] ℝ)), IsOpen U ∧ b ∈ U ∧
    (∀ L ∈ A, L z < L b) ∧ ∀ x ∈ U, (∀ L ∈ A, L x < L b) → x ∈ S

/-- The regular crossing condition uses only one supporting plane per contact. -/
def Regular (S : Set X) (z : X) : Set X :=
  {y | y ∈ interior S ∧ ∀ t ∈ Ioo (0 : ℝ) 1, point y z t ∈ frontier S →
    ∃ (U : Set X) (L : X →ₗ[ℝ] ℝ), IsOpen U ∧ point y z t ∈ U ∧
      L z < L (point y z t) ∧ ∀ x ∈ U, L x < L (point y z t) → x ∈ S}

theorem point_continuous (y z : X) : Continuous (point y z) :=
  (continuous_const.sub continuous_id).smul continuous_const |>.add
    (continuous_id.smul continuous_const)

private theorem point_zero (y z : X) : point y z 0 = y := by simp [point]

private theorem step_in_open (ho : IsOpen U) (hb : b ∈ U) (z : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Ioo (0 : ℝ) ε, point b z u ∈ U := by
  have hopen := ho.preimage (point_continuous b z)
  have h0 : 0 ∈ point b z ⁻¹' U := by rw [mem_preimage, point_zero]; exact hb
  obtain ⟨R,hR,hl⟩ := Metric.isOpen_iff.mp hopen 0 h0
  obtain ⟨u,hu,hu'⟩ := exists_between (lt_min hε hR)
  refine ⟨u,⟨hu,(lt_min_iff.mp hu').1⟩,hl ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu]
  exact (lt_min_iff.mp hu').2

theorem sector_inward (h : Sector S z b) : Inward S z b := by
  obtain ⟨U,A,ho,hb,hin,hS⟩ := h
  intro ε hε
  obtain ⟨u,hu,hm⟩ := step_in_open ho hb z hε
  refine ⟨u,hu,hS _ hm ?_⟩
  intro L hL
  rw [point, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  linarith only [mul_lt_mul_of_pos_left (hin L hL) hu.1]

private theorem point_step (y z : X) (t u : ℝ) :
    point (point y z t) z u = point y z (t + u * (1-t)) := by
  funext i
  simp only [point, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- If there were a gap, compactness of the parameter interval would give a
    last point in S before an exterior parameter. A forward step contradicts it. -/
theorem segment_in_solid (hc : IsClosed S) (hy : y ∈ S)
    (h : ∀ t ∈ Ico (0 : ℝ) 1, point y z t ∈ frontier S → Inward S z (point y z t))
    (a : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) : point y z a ∈ S := by
  by_contra hout
  have hK : IsCompact (Icc 0 a ∩ (point y z ⁻¹' S)) :=
    isCompact_Icc.inter_right (hc.preimage (point_continuous y z))
  have h0 : 0 ∈ point y z ⁻¹' S := by rw [mem_preimage, point_zero]; exact hy
  obtain ⟨t,⟨⟨ht,hta⟩,hm⟩,hmax⟩ := hK.exists_isGreatest ⟨0,⟨le_rfl,ha.1⟩,h0⟩
  change point y z t ∈ S at hm
  have hlt := lt_of_le_of_ne hta (fun he => hout (he ▸ hm))
  have ht1 := hlt.trans_le ha.2
  have hin : Inward S z (point y z t) := by
    by_cases hi : point y z t ∈ interior S
    · intro ε hε
      obtain ⟨u,hu,hs⟩ := step_in_open isOpen_interior hi z hε
      exact ⟨u,hu,interior_subset hs⟩
    · exact h t ⟨ht,ht1⟩ ⟨subset_closure hm,hi⟩
  have hp := sub_pos.mpr ht1
  obtain ⟨u,hu,hs⟩ := hin _ (div_pos (sub_pos.mpr hlt) hp)
  rw [point_step] at hs
  have hs' := (lt_div_iff₀ hp).mp hu.2
  have h₁ : t < t + u * (1-t) := lt_add_of_pos_right t (mul_pos hu.1 hp)
  have h₂ : t + u * (1-t) ≤ a := by linarith only [hs']
  exact (not_le_of_gt h₁) (hmax ⟨⟨ht.trans h₁.le,h₂⟩,hs⟩)

theorem regular_segment (hc : IsClosed S) (hy : y ∈ Regular S z) (a : ℝ)
    (ha : a ∈ Icc (0 : ℝ) 1) : point y z a ∈ S := by
  refine segment_in_solid hc (interior_subset hy.1) ?_ a ha
  intro t ht hb
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (by
    rintro rfl
    rw [point_zero] at hb
    exact hb.2 hy.1)
  obtain ⟨U,L,ho,hm,hs,hS⟩ := hy.2 t ⟨ht',ht.2⟩ hb
  apply sector_inward
  refine ⟨U,{L},ho,hm,?_,fun x hx hx' => hS x hx (hx' L rfl)⟩
  rintro _ rfl
  exact hs

def Sees (S : Set X) (z : X) : Prop :=
  ∀ y ∈ S, ∀ a ∈ Icc (0 : ℝ) 1, point y z a ∈ S

/-- Closedness transfers segment containment to every endpoint in the solid. -/
theorem sees_of_dense (hc : IsClosed S) (hd : S ⊆ closure (Regular S z)) : Sees S z := by
  intro y hy a ha
  have hf : Continuous (fun v => point v z a) :=
    (continuous_id.const_smul (1-a)).add continuous_const
  have hpre : Regular S z ⊆ (fun v => point v z a) ⁻¹' S :=
    fun _ hv => regular_segment hc hv a ha
  exact closure_minimal hpre (hc.preimage hf) (hd hy)

theorem sees_of_local (hc : IsClosed S) (hl : ∀ b ∈ frontier S, Inward S z b) :
    Sees S z :=
  fun _ hy => segment_in_solid hc hy (fun _ _ hb => hl _ hb)

theorem center_mem (hne : S.Nonempty) (hs : Sees S z) : z ∈ S := by
  obtain ⟨y,hy⟩ := hne
  simpa only [point,sub_self,zero_smul,one_smul,zero_add] using hs y hy 1 ⟨zero_le_one,le_rfl⟩

/-- The inverse affine map pulls the open set W back to a neighborhood of
    every point short of the endpoint. -/
theorem visible_of_open (ho : IsOpen W) (hz : z ∈ W) (h : ∀ x ∈ W, Sees S x) :
    Visible S z := by
  intro y hy t ht
  have hp := sub_pos.mpr ht.2
  let f : X → X := fun v => (1-t)⁻¹ • (v - t • y)
  have hf : Continuous f := (continuous_id.sub continuous_const).const_smul _
  have hs : f ⁻¹' W ⊆ S := by
    intro v hv
    have hm := h (f v) hv y hy (1-t) ⟨hp.le,sub_le_self _ ht.1⟩
    unfold point f at hm
    rw [sub_sub_cancel, smul_inv_smul₀ hp.ne', add_comm, sub_add_cancel] at hm
    exact hm
  apply interior_maximal hs (ho.preimage hf)
  rw [mem_preimage]
  unfold f
  rw [add_sub_cancel_right, inv_smul_smul₀ hp.ne']
  exact hz

/-- The generic-ray version needs the specified regular endpoints to be dense
    for each center. The regular sets are allowed to depend on the center. -/
theorem visible_of_dense (hc : IsClosed S) (ho : IsOpen W) (hz : z ∈ W)
    (hd : ∀ x ∈ W, S ⊆ closure (Regular S x)) : Visible S z :=
  visible_of_open ho hz (fun x hx => sees_of_dense hc (hd x hx))

theorem visible_of_local (hc : IsClosed S) (ho : IsOpen W) (hz : z ∈ W)
    (hl : ∀ x ∈ W, ∀ b ∈ frontier S, Inward S x b) : Visible S z :=
  visible_of_open ho hz (fun x hx => sees_of_local hc (hl x hx))

theorem visible_of_sectors (hc : IsClosed S) (ho : IsOpen W) (hz : z ∈ W)
    (hl : ∀ x ∈ W, ∀ b ∈ frontier S, Sector S x b) : Visible S z :=
  visible_of_local hc ho hz (fun x hx b hb => sector_inward (hl x hx b hb))

/-- Either source of visibility can be used in the coning theorem. The apex
    is also proved to lie in S, using just nonemptiness of the solid. -/
theorem coning {ι : Type*} (faces : ι → Set X) (hc : IsClosed S)
    (hb : Bornology.IsBounded S) (hne : S.Nonempty) (ho : IsOpen W) (hz : z ∈ W)
    (hvis : (∀ x ∈ W, S ⊆ closure (Regular S x)) ∨
      (∀ x ∈ W, ∀ b ∈ frontier S, Inward S x b))
    (h : (⋃ i, faces i) = frontier S)
    (hclosed : ∀ i, IsClosed (faces i)) (hconv : ∀ i, Convex ℝ (faces i)) :
    let C := fun i => convexHull ℝ (insert z (faces i))
    (⋃ i, C i) = S ∧ (∀ i, IsClosed (C i)) ∧
      (∀ i, C i ∩ frontier S = faces i) ∧
      ∀ i j, C i ∩ C j = convexHull ℝ (insert z (faces i ∩ faces j)) := by
  have hs : ∀ x ∈ W, Sees S x := by
    rcases hvis with hd|hl
    · exact fun x hx => sees_of_dense hc (hd x hx)
    · exact fun x hx => sees_of_local hc (hl x hx)
  exact Cone.convex_coning faces hc hb (center_mem hne (hs z hz))
    (visible_of_open ho hz hs) h hclosed hconv

/-- Proper planes through a fixed center have open dense complements. -/
private theorem plane_dense (L : X →ₗ[ℝ] ℝ) (hL : L ≠ 0) (z : X) :
    Dense {x | L x ≠ L z} := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨y,hy⟩
  by_cases he : L y = L z
  · obtain ⟨w,hw⟩ : ∃ w, L w ≠ L z := by
      by_contra! hn
      apply hL
      apply LinearMap.ext
      intro v
      exact (hn v).trans ((hn 0).symm.trans (map_zero L))
    obtain ⟨u,hu,hs⟩ := step_in_open ho hy w zero_lt_one
    refine ⟨_,hs,?_⟩
    change L (point y w u) ≠ L z
    rw [point, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, he]
    intro h
    apply hw
    apply mul_left_cancel₀ hu.1.ne'
    linarith only [h]
  · exact ⟨y,hy,he⟩

theorem avoid_planes (A : Set (X →ₗ[ℝ] ℝ)) (hf : A.Finite) (hn : ∀ L ∈ A, L ≠ 0) (z : X) :
    Dense {x | ∀ L ∈ A, L x ≠ L z} := by
  refine hf.induction_on (C := fun s => (∀ L ∈ s, L ≠ 0) →
    Dense {x | ∀ L ∈ s, L x ≠ L z}) ?_ ?_ hn
  · simp
  · intro a s _ _ ih ha
    have he : {x | ∀ L ∈ insert a s, L x ≠ L z} =
        {x | a x ≠ a z} ∩ {x | ∀ L ∈ s, L x ≠ L z} := by ext; simp
    rw [he]
    exact (plane_dense a (ha a (mem_insert _ _)) z).inter_of_isOpen_left
      (ih (fun L hL => ha L (mem_insert_of_mem _ hL)))
      (isOpen_ne_fun a.continuous_on_pi continuous_const)

/-- The exceptional planes can depend on z. Only boundary points off their
    union require a single local half-space description. -/
def FiniteExceptions (S : Set X) (z : X) : Prop :=
  ∃ A : Set (X →ₗ[ℝ] ℝ), A.Finite ∧ (∀ L ∈ A, L ≠ 0) ∧
    ∀ b ∈ frontier S, (∀ L ∈ A, L b ≠ L z) →
      ∃ (U : Set X) (L : X →ₗ[ℝ] ℝ), IsOpen U ∧ b ∈ U ∧
        L z < L b ∧ ∀ x ∈ U, L x < L b → x ∈ S

theorem dense_of_exceptions (hsolid : closure (interior S) = S) (he : FiniteExceptions S z) :
    S ⊆ closure (Regular S z) := by
  obtain ⟨A,hf,hn,h⟩ := he
  let V := {x | ∀ L ∈ A, L x ≠ L z}
  have hd : Dense V := avoid_planes A hf hn z
  have hi : interior S ∩ V ⊆ Regular S z := by
    rintro y ⟨hy,hv⟩
    refine ⟨hy,?_⟩
    intro t ht hb
    apply h _ hb
    intro L hL
    rw [point, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    intro he
    apply hv L hL
    apply mul_left_cancel₀ (sub_pos.mpr ht.2).ne'
    linarith only [he]
  have hsub : interior S ⊆ closure (Regular S z) :=
    fun x hx => closure_mono hi (isOpen_interior.inter_closure ⟨hx,hd x⟩)
  exact hsolid.ge.trans (closure_minimal hsub isClosed_closure)

theorem visible_of_exceptions (hc : IsClosed S) (hsolid : closure (interior S) = S)
    (ho : IsOpen W) (hz : z ∈ W) (he : ∀ x ∈ W, FiniteExceptions S x) : Visible S z :=
  visible_of_dense hc ho hz (fun x hx => dense_of_exceptions hsolid (he x hx))

#print axioms avoid_planes
#print axioms dense_of_exceptions
#print axioms visible_of_exceptions
#print axioms point_continuous
#print axioms sector_inward
#print axioms segment_in_solid
#print axioms regular_segment
#print axioms sees_of_dense
#print axioms sees_of_local
#print axioms center_mem
#print axioms visible_of_open
#print axioms visible_of_dense
#print axioms visible_of_local
#print axioms visible_of_sectors
#print axioms coning

end
end PolyHex.Visibility
