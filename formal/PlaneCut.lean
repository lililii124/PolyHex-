import TheoremOne
import Mathlib.Tactic.FieldSimp

/-!
# A face-to-face decomposition by finitely many affine planes

A plane is specified by a nonzero linear functional L i on real three-space
and a constant d i. The true sign chooses the upper side. Only open chambers
meeting the interior of the domain are retained. Their weak inequalities
define closed, bounded, full-dimensional convex polyhedra.
-/

namespace PolyHex.PlaneCut
noncomputable section
open Cubical Prescribed Set
variable {I : Type} (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ)
variable {K : Set X}

def normal (s : I → Bool) (i : I) : X →ₗ[ℝ] ℝ :=
  if s i then L i else -L i

def level (s : I → Bool) (i : I) : ℝ := if s i then d i else -d i

def strict (s : I → Bool) := {x : X | ∀ i, level d s i < normal L s i x}

def cell (s : I → Bool) := {x : X | ∀ i, level d s i ≤ normal L s i x}

def Active (K : Set X) (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ) (s : I → Bool) :=
  (strict L d s ∩ interior K).Nonempty

theorem linear_continuous (f : X →ₗ[ℝ] ℝ) : Continuous f := by
  let e := Pi.basisFun ℝ (Fin 3)
  have eq : (f : X → ℝ) = fun x => ∑ k, x k * f (e k) := by
    funext x
    have rep : ∑ k, x k • e k = x := by
      funext j
      simp [e, Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
    conv_lhs => rw [← rep]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [eq]
  exact continuous_finset_sum _ (fun k _ => (continuous_apply k).mul continuous_const)

theorem cell_closed (s : I → Bool) : IsClosed (cell L d s) := by
  rw [cell, Set.setOf_forall]
  exact isClosed_iInter (fun i => isClosed_le continuous_const (linear_continuous _))

theorem strict_open [Fintype I] (s : I → Bool) : IsOpen (strict L d s) := by
  rw [strict, Set.setOf_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (linear_continuous _))

theorem cell_convex (s : I → Bool) : Convex ℝ (cell L d s) := by
  rw [cell, Set.setOf_forall]
  exact convex_iInter (fun i => convex_halfSpace_ge (normal L s i).isLinear _)

theorem strict_convex (s : I → Bool) : Convex ℝ (strict L d s) := by
  rw [strict, Set.setOf_forall]
  exact convex_iInter (fun i => convex_halfSpace_gt (normal L s i).isLinear _)

theorem weak (s : I → Bool) : strict L d s ⊆ cell L d s := fun _ hx i => (hx i).le

theorem closure_strict (s : I → Bool) (ne : (strict L d s).Nonempty) :
    closure (strict L d s) = cell L d s := by
  obtain ⟨x,hx⟩ := ne
  refine Set.Subset.antisymm (closure_minimal (weak L d s) (cell_closed L d s)) ?_
  intro y hy
  have sub : openSegment ℝ x y ⊆ strict L d s := by
    rintro _ ⟨a,b,ha,hb,sum,rfl⟩ i
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    calc
      level d s i = a * level d s i + b * level d s i := by rw [← add_mul, sum, one_mul]
      _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hx i) ha)
        (mul_le_mul_of_nonneg_left (hy i) hb.le)
  exact closure_mono sub (segment_subset_closure_openSegment (right_mem_segment ℝ x y))

theorem avoids (s : I → Bool) {x : X} (hx : x ∈ strict L d s) (i : I) : L i x ≠ d i := by
  intro eq
  have h := hx i
  cases hs : s i <;> simp [normal, level, hs, eq] at h

theorem separating {s t : I → Bool} {x : X} (hx : x ∈ strict L d s)
    (hy : x ∈ cell L d t) : s = t := by
  funext i
  have a := hx i
  have b := hy i
  cases hs : s i <;> cases ht : t i <;> try rfl
  all_goals simp only [normal, level, hs, ht, if_true, Bool.false_eq_true, if_false,
    LinearMap.neg_apply] at a b
  all_goals linarith only [a,b]

theorem strict_inside (D : Domain K)
    (skin : ∀ x ∈ frontier K, ∃ i, L i x = d i) {s : I → Bool} (hs : Active K L d s) :
    strict L d s ⊆ interior K := by
  have incl : strict L d s ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hy : x ∈ interior K
    · exact Or.inl hy
    refine Or.inr (fun inK => ?_)
    obtain ⟨i,eq⟩ := skin x (D.compact.isClosed.frontier_eq.symm ▸
      (show x ∈ K \ interior K from ⟨inK,hy⟩))
    exact avoids L d s hx i eq
  exact IsPreconnected.subset_left_of_subset_union isOpen_interior
    D.compact.isClosed.isOpen_compl
    (Set.disjoint_left.mpr (fun _ h h' => h' (interior_subset h))) incl hs
    (strict_convex L d s).isPreconnected

theorem inside (D : Domain K) (skin : ∀ x ∈ frontier K, ∃ i, L i x = d i)
    {s : I → Bool} (hs : Active K L d s) : cell L d s ⊆ K := by
  rw [← closure_strict L d s (hs.mono Set.inter_subset_left)]
  exact closure_minimal ((strict_inside L d D skin hs).trans interior_subset) D.compact.isClosed

theorem compact (D : Domain K) (skin : ∀ x ∈ frontier K, ∃ i, L i x = d i)
    {s : I → Bool} (hs : Active K L d s) : IsCompact (cell L d s) :=
  D.compact.of_isClosed_subset (cell_closed L d s) (inside L d D skin hs)

theorem full [Fintype I] {s : I → Bool} (hs : Active K L d s) :
    (interior (cell L d s)).Nonempty :=
  (hs.mono Set.inter_subset_left).mono (interior_maximal (weak L d s) (strict_open L d s))

theorem distinct : Function.Injective (fun s : {s // Active K L d s} => cell L d s.val) := by
  intro s t eq
  obtain ⟨x,hx,_⟩ := s.property
  change cell L d s.val = cell L d t.val at eq
  apply Subtype.ext
  exact separating L d hx (eq ▸ weak L d s.val hx)

/- Contact with one bounding plane and contact of two closed cells. -/

theorem on_plane (s : I → Bool) (i : I) (x : X) :
    normal L s i x = level d s i ↔ L i x = d i := by
  cases h : s i <;> simp [normal, level, h]

theorem cell_extreme (s : I → Bool) (i : I) :
    IsExtreme ℝ (cell L d s) (cell L d s ∩ {x | L i x = d i}) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  rintro x hx y hy z hz ⟨a,b,ha,hb,sum,rfl⟩
  have eq := (on_plane L d s i _).mpr hz.2
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at eq
  have left := mul_nonneg ha.le (sub_nonneg.mpr (hx i))
  have right := mul_nonneg hb.le (sub_nonneg.mpr (hy i))
  have combine := congrArg (fun t => t * level d s i) sum
  dsimp only at combine
  have p : a * (normal L s i x - level d s i) = 0 := by
    linarith only [left, right, eq, combine]
  have q : b * (normal L s i y - level d s i) = 0 := by
    linarith only [left, right, eq, combine]
  exact ⟨⟨hx, (on_plane L d s i x).mp (sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left ha.ne'))⟩,
    ⟨hy, (on_plane L d s i y).mp (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left hb.ne'))⟩⟩

theorem opposite {s t : I → Bool} {x : X} (hx : x ∈ cell L d s)
    (hy : x ∈ cell L d t) {i : I} (ne : s i ≠ t i) : L i x = d i := by
  have l := hx i
  have r := hy i
  cases hs : s i <;> cases ht : t i <;>
    simp [normal, level, hs, ht] at ne l r <;> exact le_antisymm (by assumption) (by assumption)

theorem meet (s t : I → Bool) :
    IsExtreme ℝ (cell L d s) (cell L d s ∩ cell L d t) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hx y hy z hz seg
  have transfer (i : I) :
      level d t i ≤ normal L t i x ∧ level d t i ≤ normal L t i y := by
    by_cases eq : s i = t i
    · simpa only [normal, level, eq] using And.intro (hx i) (hy i)
    · have contact := opposite L d hz.1 hz.2 eq
      obtain ⟨p,q⟩ := (cell_extreme L d s i).2 hx hy ⟨hz.1, contact⟩ seg
      exact ⟨((on_plane L d t i x).mpr p.2).symm.le, ((on_plane L d t i y).mpr q.2).symm.le⟩
  exact ⟨⟨hx,fun i => (transfer i).1⟩, ⟨hy,fun i => (transfer i).2⟩⟩

/- Small perturbations and density off all the planes. -/

theorem small_step {U : Set X} (ho : IsOpen U) {x : X} (hx : x ∈ U) (u : X) :
    ∃ t : ℝ, 0 < t ∧ x + t • u ∈ U := by
  let f := fun t : ℝ => x + t • u
  have cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have atZero : (0 : ℝ) ∈ f ⁻¹' U := by simpa [f] using hx
  obtain ⟨ε, pos, ball⟩ := Metric.isOpen_iff.mp (ho.preimage cont) 0 atZero
  refine ⟨ε / 2, half_pos pos, ball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos pos)]
  exact half_lt_self pos

theorem negative_direction {f : X →ₗ[ℝ] ℝ} (nz : f ≠ 0) : ∃ u, f u < 0 := by
  by_contra h
  have ge (x : X) : 0 ≤ f x := not_lt.mp (fun hx => h ⟨x,hx⟩)
  apply nz
  apply LinearMap.ext
  intro x
  have neg := ge (-x)
  rw [map_neg] at neg
  exact le_antisymm (neg_nonneg.mp neg) (ge x)

theorem off_dense {f : X →ₗ[ℝ] ℝ} (nz : f ≠ 0) (c : ℝ) : Dense {x | f x ≠ c} := by
  apply dense_iff_inter_open.mpr
  rintro U ho ⟨x,hx⟩
  by_cases eq : f x = c
  · obtain ⟨u,lt⟩ := negative_direction nz
    obtain ⟨t,pos,near⟩ := small_step ho hx u
    refine ⟨_,near,?_⟩
    change f (x + t • u) ≠ c
    rw [map_add, map_smul, smul_eq_mul, eq]
    exact (add_lt_of_neg_right c (mul_neg_of_pos_of_neg pos lt)).ne
  · exact ⟨x,hx,eq⟩

theorem generic_dense [Fintype I] (nz : ∀ i, L i ≠ 0) :
    Dense {x : X | ∀ i, L i x ≠ d i} := by
  classical
  have aux (J : Finset I) : Dense {x : X | ∀ i ∈ J, L i x ≠ d i} := by
    induction J using Finset.induction_on with
    | empty => simp
    | @insert i J _ ih =>
      have h := (off_dense (nz i) (d i)).inter_of_isOpen_left ih
        (isOpen_ne_fun (linear_continuous _) continuous_const)
      have eq : {x : X | ∀ k ∈ insert i J, L k x ≠ d k} =
          {x | L i x ≠ d i} ∩ {x | ∀ k ∈ J, L k x ≠ d k} := by
        ext x
        simp
      rw [eq]
      exact h
  simpa using aux Finset.univ

theorem interior_cell [Fintype I] (nz : ∀ i, L i ≠ 0) (s : I → Bool) :
    interior (cell L d s) = strict L d s := by
  refine Set.Subset.antisymm ?_ (interior_maximal (weak L d s) (strict_open L d s))
  intro x hx i
  have nonzero : normal L s i ≠ 0 := by
    cases eq : s i <;> simp [normal, eq, nz i]
  obtain ⟨u,lt⟩ := negative_direction nonzero
  obtain ⟨t,pos,near⟩ := small_step isOpen_interior hx u
  have le := (show x + t • u ∈ cell L d s from interior_subset near) i
  rw [map_add, map_smul, smul_eq_mul] at le
  exact lt_of_le_of_lt le (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg pos lt))

theorem disjoint_interior [Fintype I] (nz : ∀ i, L i ≠ 0)
    {s t : I → Bool} (ne : s ≠ t) :
    Disjoint (interior (cell L d s)) (cell L d t) := by
  rw [interior_cell L d nz]
  exact Set.disjoint_left.mpr (fun _ hx hy => ne (separating L d hx hy))

theorem cover [Fintype I] (D : Domain K) (nz : ∀ i, L i ≠ 0)
    (skin : ∀ x ∈ frontier K, ∃ i, L i x = d i) :
    (⋃ s : {s // Active K L d s}, cell L d s.val) = K := by
  classical
  let B := ⋃ s : {s // Active K L d s}, cell L d s.val
  have closed : IsClosed B := isClosed_iUnion_of_finite (fun _ => cell_closed L d _)
  have generic : interior K ∩ {x : X | ∀ i, L i x ≠ d i} ⊆ B := by
    intro x hx
    let s := fun i => decide (d i < L i x)
    have strictAt : x ∈ strict L d s := by
      intro i
      rcases lt_or_gt_of_ne (hx.2 i) with lo | hi
      · simp [s, level, normal, not_lt.mpr lo.le, lo]
      · simp [s, level, normal, hi]
    exact Set.mem_iUnion.mpr ⟨⟨s,x,strictAt,hx.1⟩,weak L d s strictAt⟩
  have inner : interior K ⊆ B :=
    ((generic_dense L d nz).open_subset_closure_inter isOpen_interior).trans
      (closure_minimal generic closed)
  refine Set.Subset.antisymm (Set.iUnion_subset (fun s => inside L d D skin s.property)) ?_
  have h := closure_minimal inner closed
  rw [D.solid] at h
  exact h

/- An extreme point is determined by the planes through it. -/

def tight (x : X) : Set I := {i | L i x = d i}

theorem extend_at [Fintype I] {s : I → Bool} {x y : X} (hx : x ∈ cell L d s)
    (agree : tight L d x ⊆ tight L d y) :
    ∃ t : ℝ, 0 < t ∧ x + t • (x - y) ∈ cell L d s := by
  let U := {z : X | ∀ i, i ∉ tight L d x → level d s i < normal L s i z}
  have op : IsOpen U := by
    unfold U
    rw [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    by_cases h : i ∈ tight L d x
    · simp [h]
    · simp only [h, not_false_eq_true, true_implies]
      exact isOpen_lt continuous_const (linear_continuous _)
  have mem : x ∈ U := by
    intro i h
    exact lt_of_le_of_ne (hx i) (fun eq => h ((on_plane L d s i x).mp eq.symm))
  obtain ⟨t, pos, near⟩ := small_step op mem (x-y)
  refine ⟨t, pos, fun i => ?_⟩
  by_cases h : i ∈ tight L d x
  · rw [map_add, map_smul, map_sub, (on_plane L d s i x).mpr h,
        (on_plane L d s i y).mpr (agree h), sub_self, smul_zero, add_zero]
  · exact (near i h).le

theorem extend_segment (x y : X) {t : ℝ} (ht : 0 < t) :
    x ∈ openSegment ℝ y (x + t • (x-y)) := by
  have pos : 0 < t + 1 := add_pos ht one_pos
  refine ⟨t / (t+1), 1 / (t+1), div_pos ht pos, div_pos one_pos pos, ?_, ?_⟩
  · rw [← add_div, div_self pos.ne']
  · funext k
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [pos.ne']
    ring

theorem unique_by_tight [Fintype I] {s : I → Bool} {x y : X}
    (hx : x ∈ (cell L d s).extremePoints ℝ) (hy : y ∈ cell L d s)
    (agree : tight L d x ⊆ tight L d y) : y = x := by
  obtain ⟨t, pos, step⟩ := extend_at L d hx.1 agree
  exact ((mem_extremePoints.mp hx).2 y hy _ step (extend_segment x y pos)).1

theorem finite_extreme [Fintype I] (s : I → Bool) : ((cell L d s).extremePoints ℝ).Finite := by
  classical
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective (fun x : (cell L d s).extremePoints ℝ => tight L d x.val)
  intro x y eq
  change tight L d x.val = tight L d y.val at eq
  exact Subtype.ext (unique_by_tight L d y.property x.property.1 eq.symm.subset)

/-- All indexing is by a subtype of the finite set of Boolean sign words.
    The cell predicate itself is the finite list of closed linear inequalities. -/
structure Decomposition (K : Set X) (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ) : Prop where
  cover : (⋃ s : {s // Active K L d s}, cell L d s.val) = K
  distinct : Function.Injective (fun s : {s // Active K L d s} => cell L d s.val)
  closed : ∀ s, IsClosed (cell L d s)
  convex : ∀ s, Convex ℝ (cell L d s)
  compact : ∀ s, Active K L d s → IsCompact (cell L d s)
  bounded : ∀ s, Active K L d s → Bornology.IsBounded (cell L d s)
  full : ∀ s, Active K L d s → (interior (cell L d s)).Nonempty
  strict_part : ∀ s, interior (cell L d s) = strict L d s
  meet : ∀ s t, IsExtreme ℝ (cell L d s) (cell L d s ∩ cell L d t)
  disjoint : ∀ s t, s ≠ t → Disjoint (interior (cell L d s)) (cell L d t)
  vertices : ∀ s, ((cell L d s).extremePoints ℝ).Finite
  cuts : ∀ s i, IsExtreme ℝ (cell L d s) (cell L d s ∩ {x | L i x = d i})

theorem decompose [Fintype I] (D : Domain K) (nz : ∀ i, L i ≠ 0)
    (skin : ∀ x ∈ frontier K, ∃ i, L i x = d i) : Decomposition K L d where
  cover := cover L d D nz skin
  distinct := distinct L d
  closed := cell_closed L d
  convex := cell_convex L d
  compact := fun _ hs => compact L d D skin hs
  bounded := fun _ hs => (compact L d D skin hs).isBounded
  full := fun _ hs => full L d hs
  strict_part := interior_cell L d nz
  meet := meet L d
  disjoint := fun _ _ ne => disjoint_interior L d nz ne
  vertices := finite_extreme L d
  cuts := cell_extreme L d

#print axioms linear_continuous
#print axioms closure_strict
#print axioms strict_inside
#print axioms compact
#print axioms full
#print axioms distinct
#print axioms cell_extreme
#print axioms meet
#print axioms generic_dense
#print axioms interior_cell
#print axioms disjoint_interior
#print axioms cover
#print axioms extend_at
#print axioms unique_by_tight
#print axioms finite_extreme
#print axioms decompose

end
end PolyHex.PlaneCut
