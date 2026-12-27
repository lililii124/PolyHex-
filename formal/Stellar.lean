import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace PolyHex.Stellar
noncomputable section
open Set
open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-!
# Stellar subdivision in barycentric coordinates

Let a be a point of the standard simplex. Its positive coordinates are exactly
the vertices of the face being subdivided. The i-th maximal simplex replaces
the old vertex e_i by a. All arguments include zero coordinates of a.
-/

variable {a x : ι → ℝ} {i j : ι}

def support (a : ι → ℝ) := {k | 0 < a k}

def vertex [DecidableEq ι] (i : ι) : ι → ℝ := fun j => if i = j then 1 else 0

def face (U : Set ι) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∀ k ∉ U, x k = 0}

def cell (a : ι → ℝ) (i : ι) : Set (ι → ℝ) :=
  {x | x ∈ stdSimplex ℝ ι ∧ ∀ k, x i * a k ≤ x k * a i}

theorem support_nonempty (ha : a ∈ stdSimplex ℝ ι) : (support a).Nonempty := by
  have h : ∑ k, a k ≠ 0 := by rw [ha.2]; exact one_ne_zero
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨k, lt_of_le_of_ne (ha.1 k) (Ne.symm hk)⟩

theorem cover (ha : a ∈ stdSimplex ℝ ι) :
    (⋃ i ∈ support a, cell a i) = stdSimplex ℝ ι := by
  ext x
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨i, _, hx⟩
    exact hx.1
  · intro hx
    let T := Finset.univ.filter fun k => 0 < a k
    have mem (k : ι) : k ∈ T ↔ 0 < a k := by simp [T]
    obtain ⟨k, hk⟩ := support_nonempty ha
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image T (fun k => x k / a k)
      ⟨k, (mem k).mpr hk⟩
    have ip := (mem i).mp hi
    refine ⟨i, ip, hx, ?_⟩
    intro j
    by_cases jp : 0 < a j
    · exact (div_le_div_iff₀ ip jp).mp (hmin j ((mem j).mpr jp))
    · have z : a j = 0 := le_antisymm (not_lt.mp jp) (ha.1 j)
      rw [z, mul_zero]
      exact mul_nonneg (hx.1 j) ip.le

theorem convex_cell (a : ι → ℝ) (i : ι) : Convex ℝ (cell a i) := by
  intro x hx y hy u v hu hv sum
  refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 hu hv sum, ?_⟩
  intro k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (hx.2 k) hu, mul_le_mul_of_nonneg_left (hy.2 k) hv]

theorem convex_face (U : Set ι) : Convex ℝ (face U) := by
  intro x hx y hy u v hu hv sum
  refine ⟨convex_stdSimplex ℝ ι hx.1 hy.1 hu hv sum, ?_⟩
  intro k hk
  simp [hx.2 k hk, hy.2 k hk]

variable [DecidableEq ι]

theorem expand (x : ι → ℝ) : ∑ k, x k • vertex k = x := by
  ext j
  simp [Finset.sum_apply, vertex]

theorem face_hull (U : Set ι) : face U = convexHull ℝ (vertex '' U) := by
  classical
  apply Set.Subset.antisymm
  · intro x hx
    let t := Finset.univ.filter (fun k => k ∈ U)
    have mt (k : ι) : k ∈ t ↔ k ∈ U := by simp [t]
    have sum : ∑ k ∈ t, x k = 1 :=
      (Finset.sum_subset (Finset.subset_univ t)
        (fun k _ h => hx.2 k ((mt k).not.mp h))).trans hx.1.2
    have sumv : ∑ k ∈ t, x k • vertex k = x := by
      refine Eq.trans (Finset.sum_subset (Finset.subset_univ t) ?_) (expand x)
      intro k _ hk
      rw [hx.2 k ((mt k).not.mp hk), zero_smul]
    rw [← sumv]
    exact (convex_convexHull ℝ _).sum_mem (fun k _ => hx.1.1 k) sum
      (fun k hk => subset_convexHull ℝ _ ⟨k, (mt k).mp hk, rfl⟩)
  · apply convexHull_min _ (convex_face U)
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨ite_eq_mem_stdSimplex ℝ k, ?_⟩
    intro j hj
    exact if_neg (fun h : k = j => hj (h ▸ hk))

/-- Replace e_i by a, fixing every other old vertex. -/
def replaceMap (a : ι → ℝ) (i : ι) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.id + (LinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight (a - vertex i)

omit [Fintype ι] in
theorem replace_apply (a x : ι → ℝ) (i : ι) :
    replaceMap a i x = x + x i • (a - vertex i) := rfl

def newVertex (a : ι → ℝ) (i k : ι) := if k = i then a else vertex k

omit [Fintype ι] in
theorem replace_vertex (a : ι → ℝ) (i : ι) :
    replaceMap a i ∘ vertex = newVertex a i := by
  funext k
  rw [Function.comp_apply, replace_apply]
  by_cases hk : k = i
  · subst k
    simp [newVertex, vertex]
  · simp [newVertex, vertex, hk]

def weights (a : ι → ℝ) (i : ι) (x : ι → ℝ) :=
  x - (x i / a i) • (a - vertex i)

omit [Fintype ι] in
theorem weights_left (hi : 0 < a i) (x : ι → ℝ) :
    weights a i (replaceMap a i x) = x := by
  have h : replaceMap a i x i = x i * a i := by
    rw [replace_apply]
    simp [vertex]
    ring
  unfold weights
  rw [h, mul_div_cancel_right₀ _ hi.ne', replace_apply, add_sub_cancel_right]

omit [Fintype ι] in
theorem weights_right (hi : 0 < a i) (x : ι → ℝ) :
    replaceMap a i (weights a i x) = x := by
  have h : weights a i x i = x i / a i := by
    simp [weights, vertex]
    linarith only [div_mul_cancel₀ (x i) hi.ne']
  rw [replace_apply, h]
  exact sub_add_cancel _ _

theorem weights_mem (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) (hx : x ∈ cell a i) :
    weights a i x ∈ stdSimplex ℝ ι := by
  constructor
  · intro k
    have bound : (x i / a i) * a k ≤ x k := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hi]
      exact hx.2 k
    have nonneg := mul_nonneg (div_nonneg (hx.1.1 i) hi.le)
      ((ite_eq_mem_stdSimplex ℝ i).1 k)
    change 0 ≤ x k - x i / a i * (a k - vertex i k)
    change 0 ≤ x i / a i * vertex i k at nonneg
    linarith only [bound, nonneg]
  · have hv : ∑ k, vertex i k = 1 := (ite_eq_mem_stdSimplex ℝ i).2
    simp only [weights, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hx.1.2, ha.2, hv, sub_self, mul_zero, sub_zero]

theorem newVertex_independent (hi : 0 < a i) : AffineIndependent ℝ (newVertex a i) := by
  have old : LinearIndependent ℝ (vertex : ι → ι → ℝ) := by
    rw [Fintype.linearIndependent_iff]
    intro g h k
    rw [expand] at h
    exact congrFun h k
  have injective : Function.Injective (replaceMap a i) :=
    Function.LeftInverse.injective (weights_left hi)
  have lin := old.map' (replaceMap a i) (LinearMap.ker_eq_bot.mpr injective)
  rw [replace_vertex, linearIndependent_iff'] at lin
  exact affineIndependent_iff.mpr (fun s w _ => lin s w)

theorem old_vertex_mem (hi : 0 < a i) (hji : j ≠ i) : vertex j ∈ cell a i := by
  have h : vertex j ∈ stdSimplex ℝ ι := ite_eq_mem_stdSimplex ℝ j
  refine ⟨h, fun k => ?_⟩
  have z : vertex j i = 0 := if_neg hji
  rw [z, zero_mul]
  exact mul_nonneg (h.1 k) hi.le

omit [DecidableEq ι] in
theorem apex_mem (ha : a ∈ stdSimplex ℝ ι) (i : ι) : a ∈ cell a i :=
  ⟨ha, fun _ => (mul_comm _ _).le⟩

theorem new_vertex_mem (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) (k : ι) :
    newVertex a i k ∈ cell a i := by
  unfold newVertex
  split
  · exact apex_mem ha i
  · exact old_vertex_mem hi ‹k ≠ i›

theorem replace_face (a : ι → ℝ) (i : ι) (U : Set ι) :
    replaceMap a i '' face U = convexHull ℝ (newVertex a i '' U) := by
  rw [face_hull, LinearMap.image_convexHull, ← Set.image_comp, replace_vertex]

theorem cell_hull (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) :
    cell a i = convexHull ℝ (Set.range (newVertex a i)) := by
  apply Set.Subset.antisymm
  · rw [← Set.image_univ, ← replace_face]
    exact fun x hx =>
      ⟨weights a i x, ⟨weights_mem ha hi hx, fun k hk => (hk (Set.mem_univ k)).elim⟩,
       weights_right hi x⟩
  · apply convexHull_min _ (convex_cell a i)
    rintro _ ⟨k, rfl⟩
    exact new_vertex_mem ha hi k

omit [DecidableEq ι] in
theorem cell_of_tie (hi : 0 < a i) (hj : 0 < a j) (hx : x ∈ cell a i)
    (tie : x i * a j = x j * a i) : x ∈ cell a j := by
  refine ⟨hx.1, fun k => le_of_mul_le_mul_right ?_ hi⟩
  calc
    x j * a k * a i = x i * a k * a j := by
      rw [mul_right_comm, ← tie, mul_right_comm]
    _ ≤ x k * a i * a j := mul_le_mul_of_nonneg_right (hx.2 k) hj.le
    _ = x k * a j * a i := mul_right_comm _ _ _

omit [DecidableEq ι] in
theorem tie_of_mem (hx : x ∈ cell a i ∩ cell a j) : x i * a j = x j * a i :=
  le_antisymm (hx.1.2 j) (hx.2.2 i)

/-- The common facet omits exactly the j-th vertex in the i-th simplex. -/
theorem shared_hull (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) (hj : 0 < a j)
    (hij : i ≠ j) :
    cell a i ∩ cell a j = convexHull ℝ (newVertex a i '' ({j}ᶜ : Set ι)) := by
  apply Set.Subset.antisymm
  · rw [← replace_face]
    intro x hx
    refine ⟨weights a i x, ⟨weights_mem ha hi hx.1, ?_⟩, weights_right hi x⟩
    intro k hk
    have kj : k = j := by simpa using hk
    subst k
    have tie := tie_of_mem hx
    simp only [weights, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, vertex, if_neg hij,
      sub_zero, div_mul_eq_mul_div, tie, mul_div_cancel_right₀ _ hi.ne', sub_self]
  · apply convexHull_min _ ((convex_cell a i).inter (convex_cell a j))
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨new_vertex_mem ha hi k, ?_⟩
    unfold newVertex
    split
    · exact apex_mem ha j
    · exact old_vertex_mem hj (Set.mem_compl_singleton_iff.mp hk)

private theorem vanish {u v r s : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (eq : u * r + v * s = 0) : r = 0 ∧ s = 0 := by
  have p := mul_nonneg hu.le hr
  have q := mul_nonneg hv.le hs
  have m : u * r = 0 := by linarith only [p, q, eq]
  have n : v * s = 0 := by linarith only [p, q, eq]
  exact ⟨(mul_eq_zero.mp m).resolve_left hu.ne', (mul_eq_zero.mp n).resolve_left hv.ne'⟩

omit [DecidableEq ι] in
theorem extreme_left (hi : 0 < a i) (hj : 0 < a j) :
    IsExtreme ℝ (cell a i) (cell a i ∩ cell a j) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  rintro x hx y hy z hz ⟨u, v, hu, hv, _, rfl⟩
  have tie := tie_of_mem hz
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at tie
  obtain ⟨ex, ey⟩ := vanish hu hv (sub_nonneg.mpr (hx.2 j)) (sub_nonneg.mpr (hy.2 j))
    (by linarith only [tie])
  exact ⟨⟨hx, cell_of_tie hi hj hx (sub_eq_zero.mp ex).symm⟩,
    ⟨hy, cell_of_tie hi hj hy (sub_eq_zero.mp ey).symm⟩⟩

omit [DecidableEq ι] in
theorem shared (hi : 0 < a i) (hj : 0 < a j) :
    Convex ℝ (cell a i ∩ cell a j) ∧
    IsExtreme ℝ (cell a i) (cell a i ∩ cell a j) ∧
    IsExtreme ℝ (cell a j) (cell a i ∩ cell a j) := by
  refine ⟨(convex_cell a i).inter (convex_cell a j), extreme_left hi hj, ?_⟩
  rw [Set.inter_comm]
  exact extreme_left hj hi

theorem proper (hi : 0 < a i) (hij : i ≠ j) :
    cell a i ∩ cell a j ⊂ cell a i := by
  refine ⟨Set.inter_subset_left, fun sub => ?_⟩
  have h := (sub (old_vertex_mem hi hij.symm)).2.2 i
  simp [vertex, hij.symm] at h
  exact hi.not_le h

/- Traces on every old face, including the empty face. -/

variable {U : Set ι}

omit [DecidableEq ι] in
theorem face_extreme (U : Set ι) : IsExtreme ℝ (stdSimplex ℝ ι) (face U) := by
  refine ⟨fun _ h => h.1, ?_⟩
  rintro x hx y hy z hz ⟨u, v, hu, hv, _, rfl⟩
  have vanishAt (k : ι) (hk : k ∉ U) : x k = 0 ∧ y k = 0 :=
    vanish hu hv (hx.1 k) (hy.1 k) (hz.2 k hk)
  exact ⟨⟨hx, fun k hk => (vanishAt k hk).1⟩, ⟨hy, fun k hk => (vanishAt k hk).2⟩⟩

omit [DecidableEq ι] in
theorem trace_extreme (a : ι → ℝ) (i : ι) (U : Set ι) :
    IsExtreme ℝ (cell a i) (cell a i ∩ face U) := by
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hx y hy z hz seg
  obtain ⟨fx, fy⟩ := (face_extreme U).2 hx.1 hy.1 hz.2 seg
  exact ⟨⟨hx, fx⟩, ⟨hy, fy⟩⟩

omit [DecidableEq ι] in
/-- If U omits even one vertex in the support, the trace is an old face,
    with i removed if present. -/
theorem trace_avoids (hi : 0 < a i) (miss : ¬ support a ⊆ U) :
    cell a i ∩ face U = face (U \ {i}) := by
  obtain ⟨j, hj, out⟩ := Set.not_subset.mp miss
  ext x
  constructor
  · rintro ⟨hx, hu⟩
    have z : x i = 0 := by
      have eq := hx.2 j
      rw [hu.2 j out, zero_mul, ← zero_mul (a j)] at eq
      exact le_antisymm (le_of_mul_le_mul_right eq hj) (hx.1.1 i)
    refine ⟨hu.1, fun k hk => ?_⟩
    by_cases ki : k = i
    · exact ki.symm ▸ z
    · exact hu.2 k (fun mem => hk ⟨mem, ki⟩)
  · intro hx
    have z := hx.2 i (fun h => h.2 rfl)
    refine ⟨⟨hx.1, fun k => ?_⟩, ⟨hx.1, fun k hk => hx.2 k (fun h => hk h.1)⟩⟩
    rw [z, zero_mul]
    exact mul_nonneg (hx.1.1 k) hi.le

omit [DecidableEq ι] in
theorem trace_avoids_shared (hi : 0 < a i) (miss : ¬ support a ⊆ U) :
    IsExtreme ℝ (face U) (cell a i ∩ face U) := by
  have h := face_extreme (U \ {i})
  rw [← trace_avoids hi miss] at h
  exact h.mono (fun _ hx => hx.1) Set.inter_subset_right

omit [DecidableEq ι] in
theorem unchanged (miss : ¬ support a ⊆ U) :
    ∃ i ∈ support a, cell a i ∩ face U = face U := by
  obtain ⟨i, hi, out⟩ := Set.not_subset.mp miss
  have diff : U \ {i} = U := by
    ext k
    exact ⟨fun h => h.1, fun h => ⟨h, fun eq => out ((show k = i from eq) ▸ h)⟩⟩
  exact ⟨i, hi, (trace_avoids hi miss).trans (congrArg face diff)⟩

/-- If U contains the support then restriction performs precisely the same
    replacement among the vertices of U. -/
theorem trace_contains (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) (inside : support a ⊆ U) :
    cell a i ∩ face U = convexHull ℝ (newVertex a i '' U) := by
  have zero (k : ι) (hk : k ∉ U) : a k = 0 :=
    le_antisymm (not_lt.mp (fun h => hk (inside h))) (ha.1 k)
  apply Set.Subset.antisymm
  · rw [← replace_face]
    intro x hx
    refine ⟨weights a i x, ⟨weights_mem ha hi hx.1, ?_⟩, weights_right hi x⟩
    intro k hk
    have ik : i ≠ k := fun eq => hk (eq ▸ inside hi)
    simp [weights, hx.2.2 k hk, zero k hk, vertex, ik]
  · apply convexHull_min _ ((convex_cell a i).inter (convex_face U))
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨new_vertex_mem ha hi k, ?_⟩
    unfold newVertex
    split
    · exact ⟨ha, zero⟩
    · exact ⟨ite_eq_mem_stdSimplex ℝ k, fun j hj => if_neg (fun eq : k = j => hj (eq ▸ hk))⟩

#print axioms cover
#print axioms face_hull
#print axioms newVertex_independent
#print axioms cell_hull
#print axioms shared_hull
#print axioms shared
#print axioms proper
#print axioms trace_extreme
#print axioms trace_avoids
#print axioms trace_avoids_shared
#print axioms unchanged
#print axioms trace_contains

end
end PolyHex.Stellar
