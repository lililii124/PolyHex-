import LocalKernel
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local visibility at a dihedral wedge

No choice of the interior side is prescribed. The common strict
direction suffices even when the two supporting planes coincide.
-/

namespace PolyHex.Prescribed
open Set Cubical
variable {K U : Set X} {v : X}

/-- A connected patch avoiding the frontier is wholly inside if it
    contains a point of the closed domain. -/
private theorem patch_inside {A : Set X} (cl : IsClosed K) (pc : IsPreconnected A)
    (away : ∀ x ∈ A, x ∉ frontier K) (hit : (A ∩ K).Nonempty) : A ⊆ K := by
  have step : A ∩ K ⊆ interior K := by
    intro x hx
    by_contra no
    exact away x hx.1 ⟨subset_closure hx.2,no⟩
  have cover : A ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases h : x ∈ K
    · exact Or.inl (step ⟨hx,h⟩)
    · exact Or.inr h
  have meet : (A ∩ interior K).Nonempty := hit.mono (subset_inter inter_subset_left step)
  exact (IsPreconnected.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
    (disjoint_left.mpr (fun _ hi ho => ho (interior_subset hi))) cover meet pc).trans
    interior_subset

/-- Two open sides in a neighborhood of a boundary point. On the first
    side every point can serve as a viewpoint. On the second side it
    suffices to have an open set W of viewpoints accumulating at v. -/
private theorem two_sides {B P N W : Set X} (d : Domain K) (bv : v ∈ frontier K)
    (op : IsOpen B) (mb : v ∈ B)
    (po : IsOpen P) (pv : v ∈ closure P) (wo : IsOpen W) (wv : v ∈ closure W)
    (pc : IsPreconnected P) (nc : IsPreconnected N)
    (pa : ∀ x ∈ P, x ∉ frontier K) (na : ∀ x ∈ N, x ∉ frontier K)
    (pos : ∀ y ∈ B, y ∉ N → ∀ z ∈ P, openSegment ℝ y z ⊆ P)
    (neg : ∀ y ∈ B, y ∉ P → ∀ z ∈ W, openSegment ℝ y z ⊆ N) :
    LocalKernel K v := by
  have cl := d.compact.isClosed
  have bridge {A : Set X} {y z : X} (h : openSegment ℝ y z ⊆ A) :
      segment ℝ y z ⊆ closure A :=
    segment_subset_closure_openSegment.trans (closure_mono h)
  by_cases p : (P ∩ K).Nonempty
  · have kp := closure_minimal (patch_inside cl pc pa p) cl
    obtain ⟨a,ha,_⟩ := p
    have outside : ¬(N ∩ K).Nonempty := by
      intro q
      have kn := patch_inside cl nc na q
      have all : B ⊆ K := by
        intro x hx
        by_cases hn : x ∈ N
        · exact kn hn
        · exact kp (bridge (pos x hx hn a ha) (left_mem_segment ℝ x a))
      exact bv.2 (interior_maximal all op mb)
    refine ⟨B,P,op,mb,po,pv,?_⟩
    rintro y ⟨hy,hk⟩ z hz
    exact (bridge (pos y hy (fun hn => outside ⟨y,hn,hk⟩) z hz)).trans kp
  · have solid : v ∈ closure (interior K) := d.solid.symm ▸ cl.frontier_subset bv
    obtain ⟨x,hx,hi⟩ := mem_closure_iff.mp solid B op mb
    obtain ⟨a,ha⟩ := Set.Nonempty.of_closure (show (closure W).Nonempty from ⟨v,wv⟩)
    have nx := neg x hx (fun hp => p ⟨x,hp,interior_subset hi⟩) a ha
    have xn := bridge nx (left_mem_segment ℝ x a)
    obtain ⟨b,bi,bn⟩ := mem_closure_iff.mp xn (interior K) isOpen_interior hi
    have kn := closure_minimal (patch_inside cl nc na ⟨b,bn,interior_subset bi⟩) cl
    refine ⟨B,W,op,mb,wo,wv,?_⟩
    rintro y ⟨hy,hk⟩ z hz
    exact (bridge (neg y hy (fun hp => p ⟨y,hp,hk⟩) z hz)).trans kn

private theorem above_plane (L : X →ₗ[ℝ] ℝ) {c : ℝ} {y z x : X}
    (hy : c ≤ L y) (hz : c < L z) (line : x ∈ openSegment ℝ y z) : c < L x := by
  obtain ⟨a,b,ha,hb,eq,rfl⟩ := line
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  calc
    c = a * c + b * c := by rw [← add_mul,eq,one_mul]
    _ < _ := add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hy ha.le)
      (mul_lt_mul_of_pos_left hz hb)

private theorem below_plane (L : X →ₗ[ℝ] ℝ) {c : ℝ} {y z x : X}
    (hy : L y ≤ c) (hz : L z < c) (line : x ∈ openSegment ℝ y z) : L x < c :=
  neg_lt_neg_iff.mp (above_plane (-L) (neg_le_neg hy) (neg_lt_neg hz) line)

/-- Near a convex or reflex edge, the boundary is confined to two
    half-planes meeting on their common line. Coincident planes are allowed. -/
theorem wedge_kernel (d : Domain K) (o : IsOpen U) (m : v ∈ U) (bv : v ∈ frontier K)
    (L M : X →ₗ[ℝ] ℝ) (both : ∃ w, L w < 0 ∧ M w < 0)
    (skin : ∀ x ∈ U ∩ frontier K,
      (L x = L v ∧ M v ≤ M x) ∨ (M x = M v ∧ L v ≤ L x)) : LocalKernel K v := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp o v m
  let B := Metric.ball v r
  have op : IsOpen B := Metric.isOpen_ball
  have mb : v ∈ B := Metric.mem_ball_self hr
  have cb : Convex ℝ B := by
    have h := (normSeminorm ℝ X).convex_ball v r
    rw [ball_normSeminorm] at h
    exact h
  let P := B ∩ ({x | L v < L x} ∩ {x | M v < M x})
  let N := B ∩ ({x | L x < L v} ∪ {x | M x < M v})
  let W := B ∩ ({x | L x < L v} ∩ {x | M x < M v})
  have l := L.continuous_of_finiteDimensional
  have g := M.continuous_of_finiteDimensional
  have po : IsOpen P := op.inter
    ((isOpen_lt continuous_const l).inter (isOpen_lt continuous_const g))
  have wo : IsOpen W := op.inter
    ((isOpen_lt l continuous_const).inter (isOpen_lt g continuous_const))
  obtain ⟨w,hl,hm⟩ := both
  have pv : v ∈ closure P := by
    have high : openSegment ℝ v (v-w) ⊆ {x | L v < L x} ∩ {x | M v < M x} := by
      intro x hx
      have hp : L v < L (v-w) := by
        rw [map_sub,lt_sub_iff_add_lt]
        exact add_lt_of_neg_right _ hl
      have hq : M v < M (v-w) := by
        rw [map_sub,lt_sub_iff_add_lt]
        exact add_lt_of_neg_right _ hm
      exact ⟨above_plane L le_rfl hp hx,above_plane M le_rfl hq hx⟩
    exact op.inter_closure ⟨mb,closure_mono high
      (segment_subset_closure_openSegment (left_mem_segment ℝ v (v-w)))⟩
  have wv : v ∈ closure W := by
    have low : openSegment ℝ v (v+w) ⊆ {x | L x < L v} ∩ {x | M x < M v} := by
      intro x hx
      exact ⟨below_plane L le_rfl (by rw [map_add]; exact add_lt_of_neg_right _ hl) hx,
        below_plane M le_rfl (by rw [map_add]; exact add_lt_of_neg_right _ hm) hx⟩
    exact op.inter_closure ⟨mb,closure_mono low
      (segment_subset_closure_openSegment (left_mem_segment ℝ v (v+w)))⟩
  have pc : IsPreconnected P := (cb.inter ((convex_halfSpace_gt L.isLinear (L v)).inter
    (convex_halfSpace_gt M.isLinear (M v)))).isPreconnected
  have nc : IsPreconnected N := by
    obtain ⟨a,ha,al,am⟩ := Set.Nonempty.of_closure (show (closure W).Nonempty from ⟨v,wv⟩)
    unfold N
    rw [inter_union_distrib_left]
    exact IsPreconnected.union a ⟨ha,al⟩ ⟨ha,am⟩
      (cb.inter (convex_halfSpace_lt L.isLinear _)).isPreconnected
      (cb.inter (convex_halfSpace_lt M.isLinear _)).isPreconnected
  refine two_sides d bv op mb po pv wo wv pc nc ?_ ?_ ?_ ?_
  · rintro x ⟨hx,lp,mp⟩ bd
    rcases skin x ⟨sub hx,bd⟩ with ⟨eq,_⟩ | ⟨eq,_⟩
    · exact (ne_of_lt lp) eq.symm
    · exact (ne_of_lt mp) eq.symm
  · rintro x ⟨hx,lt⟩ bd
    rcases skin x ⟨sub hx,bd⟩ with ⟨eq,le⟩ | ⟨eq,le⟩
    · exact lt.elim (not_lt.mpr eq.ge) (not_lt.mpr le)
    · exact lt.elim (not_lt.mpr le) (not_lt.mpr eq.ge)
  · rintro y hy miss z ⟨hz,lp,mp⟩ x line
    have ly : L v ≤ L y := le_of_not_gt (fun h => miss ⟨hy,Or.inl h⟩)
    have my : M v ≤ M y := le_of_not_gt (fun h => miss ⟨hy,Or.inr h⟩)
    exact ⟨cb.openSegment_subset hy hz line,
      above_plane L ly lp line,above_plane M my mp line⟩
  · rintro y hy miss z ⟨hz,ln,mn⟩ x line
    refine ⟨cb.openSegment_subset hy hz line,?_⟩
    by_cases ly : L y ≤ L v
    · exact Or.inl (below_plane L ly ln line)
    · have my : M y ≤ M v :=
        le_of_not_gt (fun h => miss ⟨hy,lt_of_not_ge ly,h⟩)
      exact Or.inr (below_plane M my mn line)

#print axioms wedge_kernel

end PolyHex.Prescribed
