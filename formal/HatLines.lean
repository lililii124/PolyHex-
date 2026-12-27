import MovingLines
import CenterSplit

/-!
# A finite test for an interior nodal move

Each directional slope is tested in physical coordinates. Along every
parallel line a point close enough to a fixed point can lie only in
closed pieces incident to the fixed point. The exterior is one more
closed piece with slope one.
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical Filter Topology
noncomputable section

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {v : X}

namespace Hat
variable (P : t.Hat v)

theorem continuous : Continuous P.f := by
  choose L eq using P.piece
  rw [continuous_iff_isClosed]
  intro s hs
  have cover : P.f ⁻¹' s =
      ((interior K)ᶜ ∩ (fun _ : X => (0:ℝ)) ⁻¹' s) ∪
        ⋃ i, (Tet (t.vertices i) ∩ (L i) ⁻¹' s) := by
    ext x
    simp only [mem_preimage,mem_union,mem_inter_iff,mem_compl_iff,mem_iUnion]
    constructor
    · intro hx
      by_cases hi : x ∈ interior K
      · obtain ⟨i,hi⟩ := (t.cover x).mp (interior_subset hi)
        exact .inr ⟨i,hi,(eq i x hi) ▸ hx⟩
      · exact .inl ⟨hi,(P.outside x hi) ▸ hx⟩
    · rintro (⟨hx,h⟩|⟨i,hx,h⟩)
      · rwa [P.outside x hx]
      · rwa [eq i x hx]
  rw [cover]
  refine (isOpen_interior.isClosed_compl.inter (hs.preimage continuous_const)).union
    (isClosed_iUnion_of_finite fun i => ?_)
  exact (finite_range _).isClosed_convexHull.inter
    (hs.preimage (L i).continuous_of_finiteDimensional)

theorem max_abs (d : Domain K) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |P.f x| ≤ M := by
  obtain ⟨c,hc⟩ := d.compact.bddAbove_image P.continuous.abs.continuousOn
  refine ⟨max c 0,le_max_right _ _,fun x => ?_⟩
  by_cases hx : x ∈ interior K
  · exact (hc ⟨x,interior_subset hx,rfl⟩).trans (le_max_left _ _)
  · rw [P.outside x hx,abs_zero]
    exact le_max_right _ _

private theorem incident (g : ℝ → X) (cg : Continuous g) (a : ℝ) {S : Set X}
    (cl : IsClosed S) : ∀ᶠ b in 𝓝[>] a, g b ∈ S → g a ∈ S := by
  by_cases h : g a ∈ S
  · exact Eventually.of_forall fun _ _ => h
  · have e : ∀ᶠ b in 𝓝 a, g b ∈ Sᶜ := (cl.isOpen_compl.preimage cg).mem_nhds h
    exact (e.filter_mono nhdsWithin_le_nhds).mono fun _ hb h' => (hb h').elim

theorem line_strict (L : Fin T → X →ᵃ[ℝ] ℝ)
    (piece : ∀ i, ∀ x ∈ Tet (t.vertices i), P.f x = L i x)
    (D : X) (slope : ∀ i, 0 < 1 + (L i).linear D) (y : X) :
    StrictMono (fun a : ℝ => a + P.f (a • D + y)) := by
  let g : ℝ → X := fun a => a • D + y
  have cg : Continuous g := (continuous_id.smul continuous_const).add continuous_const
  refine increasing_of_right (continuous_id.add (P.continuous.comp cg)) ?_
  intro a
  have inc : ∀ᶠ b in 𝓝[>] a, ∀ i, g b ∈ Tet (t.vertices i) → g a ∈ Tet (t.vertices i) :=
    eventually_all.mpr fun i => incident g cg a (finite_range _).isClosed_convexHull
  have ext := incident g cg a (isOpen_interior (s:=K)).isClosed_compl
  have gt : ∀ᶠ b in 𝓝[>] a, a < b := self_mem_nhdsWithin
  filter_upwards [inc,ext,gt] with b same outer ab
  change a + P.f (g a) < b + P.f (g b)
  by_cases hb : g b ∈ interior K
  · obtain ⟨i,hi⟩ := (t.cover _).mp (interior_subset hb)
    have eq (c : ℝ) : L i (g c) = c * (L i).linear D + L i y := by
      have h : L i (g c) = (L i).linear (c • D) + L i y := (L i).map_vadd y _
      rw [h,map_smul,smul_eq_mul]
    rw [piece i _ (same i hi),piece i _ hi,eq,eq]
    linarith [mul_pos (sub_pos.mpr ab) (slope i)]
  · rw [P.outside _ (outer hb),P.outside _ hb,add_zero,add_zero]
    exact ab

theorem roots (d : Domain K) (D : X) (y : X)
    (strict : StrictMono (fun a : ℝ => a + P.f (a • D + y))) :
    ∃! a : ℝ, a + P.f (a • D + y) = 0 := by
  obtain ⟨M,pos,mx⟩ := P.max_abs d
  let g : ℝ → ℝ := fun a => a + P.f (a • D + y)
  have cg : Continuous g :=
    continuous_id.add (P.continuous.comp ((continuous_id.smul continuous_const).add continuous_const))
  have inside : (0:ℝ) ∈ Icc (g (-M)) (g M) := by
    constructor
    · unfold g
      linarith [(abs_le.mp (mx (-M • D + y))).2]
    · unfold g
      linarith [(abs_le.mp (mx (M • D + y))).1]
  obtain ⟨a,_,ha⟩ := intermediate_value_Icc (neg_le_self pos) cg.continuousOn inside
  exact ⟨a,ha,fun _ h => strict.injective (h.trans ha.symm)⟩

#print axioms continuous
#print axioms max_abs
#print axioms line_strict
#print axioms roots
end Hat
end
end PolyHex.Prescribed.Compatible
