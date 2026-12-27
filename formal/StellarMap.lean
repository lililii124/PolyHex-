import Stellar
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Stellar subdivision of an affinely independent family in real coordinates

Barycentric evaluation is injective on the hyperplane of mass one.
It therefore preserves the intersections and extreme faces of the standard
subdivision. For four vertices in real three-space each new child spans
the whole ambient affine space.
-/

namespace PolyHex.StellarMap
noncomputable section
open Set Stellar

variable {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℝ E]
variable {v : ι → E} {a : ι → ℝ} {i j : ι} {U : Set ι}

/-- Evaluation of a coefficient vector, without requiring nonnegative entries. -/
def evaluate (v : ι → E) : (ι → ℝ) →ₗ[ℝ] E where
  toFun x := ∑ k, x k • v k
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum, smul_smul]

theorem evaluate_apply (v : ι → E) (x : ι → ℝ) : evaluate v x = ∑ k, x k • v k := rfl

theorem kernel_mass_zero (hv : AffineIndependent ℝ v) {w : ι → ℝ}
    (mass : ∑ k, w k = 0) (hw : evaluate v w = 0) : w = 0 :=
  funext fun k => affineIndependent_iff.mp hv Finset.univ w mass hw k (Finset.mem_univ k)

theorem eval_unique (hv : AffineIndependent ℝ v) {x y : ι → ℝ}
    (mass : ∑ k, x k = ∑ k, y k) (same : evaluate v x = evaluate v y) : x = y := by
  apply sub_eq_zero.mp
  refine kernel_mass_zero hv ?_ ?_
  · simp only [Pi.sub_apply, Finset.sum_sub_distrib, mass, sub_self]
  · rw [map_sub, same, sub_self]

theorem eval_injective (hv : AffineIndependent ℝ v) :
    Set.InjOn (evaluate v) (stdSimplex ℝ ι) := by
  intro x hx y hy same
  exact eval_unique hv (hx.2.trans hy.2.symm) same

theorem eval_vertex [DecidableEq ι] (v : ι → E) : evaluate v ∘ vertex = v := by
  funext k
  simp [evaluate_apply, vertex]

theorem eval_face (v : ι → E) (U : Set ι) :
    evaluate v '' face U = convexHull ℝ (v '' U) := by
  classical
  rw [face_hull, LinearMap.image_convexHull, ← Set.image_comp, eval_vertex]

theorem eval_simplex (v : ι → E) :
    evaluate v '' stdSimplex ℝ ι = convexHull ℝ (range v) := by
  have all : face (Set.univ : Set ι) = stdSimplex ℝ ι := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx, fun k h => (h (Set.mem_univ k)).elim⟩⟩
  rw [← all, eval_face, Set.image_univ]

def child (v : ι → E) (a : ι → ℝ) (i : ι) := evaluate v '' cell a i

theorem child_convex (v : ι → E) (a : ι → ℝ) (i : ι) : Convex ℝ (child v a i) :=
  (convex_cell a i).linear_image (evaluate v)

theorem cover_hull (v : ι → E) (ha : a ∈ stdSimplex ℝ ι) :
    (⋃ i ∈ support a, child v a i) = convexHull ℝ (range v) := by
  unfold child
  rw [← Set.image_iUnion₂, cover ha, eval_simplex]

section Replacement
variable [DecidableEq ι]

/-- The actual child vertices, with the chosen point in slot i. -/
def replaced (v : ι → E) (a : ι → ℝ) (i k : ι) := if k = i then evaluate v a else v k

theorem eval_new (v : ι → E) (a : ι → ℝ) (i : ι) :
    evaluate v ∘ newVertex a i = replaced v a i := by
  funext k
  by_cases h : k = i
  · simp [newVertex, replaced, h]
  · simp only [Function.comp_apply, newVertex, replaced, if_neg h]
    exact congrFun (eval_vertex v) k

theorem child_hull (v : ι → E) (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) :
    child v a i = convexHull ℝ (range (replaced v a i)) := by
  rw [child, cell_hull ha hi, LinearMap.image_convexHull, ← Set.range_comp, eval_new]

theorem replacement_mass (ha : a ∈ stdSimplex ℝ ι) (i : ι) (w : ι → ℝ) :
    ∑ k, replaceMap a i w k = ∑ k, w k := by
  have hv : ∑ k, vertex i k = 1 := (ite_eq_mem_stdSimplex ℝ i).2
  rw [replace_apply]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ha.2, hv, sub_self, mul_zero, add_zero]

theorem replacement_eval (v : ι → E) (a : ι → ℝ) (i : ι) (w : ι → ℝ) :
    evaluate v (replaceMap a i w) = evaluate (replaced v a i) w := by
  have hv (k : ι) : evaluate v (replaceMap a i (vertex k)) = replaced v a i k := by
    rw [← eval_new, ← replace_vertex]
    rfl
  conv_lhs => rw [← expand w]
  simp only [map_sum, map_smul, hv]
  rfl

/-- An affine dependence of the new vertices would induce a zero-mass
    dependence of the old vertices. The replacement map has a left inverse. -/
theorem child_independent (hv : AffineIndependent ℝ v) (ha : a ∈ stdSimplex ℝ ι)
    (hi : 0 < a i) : AffineIndependent ℝ (replaced v a i) := by
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro w mass eq
  rw [Finset.weightedVSub_eq_linear_combination _ mass] at eq
  have transformed : evaluate v (replaceMap a i w) = 0 :=
    (replacement_eval v a i w).trans eq
  have zero := kernel_mass_zero hv ((replacement_mass ha i w).trans mass) transformed
  have inj : Function.Injective (replaceMap a i) := Function.LeftInverse.injective (weights_left hi)
  have w0 : w = 0 := inj (zero.trans (map_zero _).symm)
  exact fun k => congrFun w0 k

end Replacement

theorem tetrahedron_span {p : Fin 4 → Fin 3 → ℝ} (hp : AffineIndependent ℝ p)
    {b : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4)) {k : Fin 4} (hk : 0 < b k) :
    affineSpan ℝ (child p b k) = ⊤ := by
  rw [child_hull p hb hk, affineSpan_convexHull]
  apply (child_independent hp hb hk).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]

/- The evaluation need only be injective on the simplex containing the sets. -/

theorem eval_extreme (hv : AffineIndependent ℝ v) {S T : Set (ι → ℝ)}
    (sub : S ⊆ stdSimplex ℝ ι) (ex : IsExtreme ℝ S T) :
    IsExtreme ℝ (evaluate v '' S) (evaluate v '' T) := by
  refine ⟨Set.image_mono ex.1, ?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨r,s,hr,hs,sum,eq⟩
  have mem := convex_stdSimplex ℝ ι (sub hx) (sub hy) hr.le hs.le sum
  have lift : r • x + s • y = z := eval_injective hv mem (sub (ex.1 hz))
    (by rw [map_add, map_smul, map_smul, eq])
  obtain ⟨tx, ty⟩ := ex.2 hx hy hz ⟨r,s,hr,hs,sum,lift⟩
  exact ⟨⟨x,tx,rfl⟩, ⟨y,ty,rfl⟩⟩

theorem child_inter (hv : AffineIndependent ℝ v) (a : ι → ℝ) (i j : ι) :
    child v a i ∩ child v a j = evaluate v '' (cell a i ∩ cell a j) :=
  ((eval_injective hv).image_inter (fun _ h => h.1) (fun _ h => h.1)).symm

theorem shared_face (hv : AffineIndependent ℝ v) (hi : 0 < a i) (hj : 0 < a j) :
    Convex ℝ (child v a i ∩ child v a j) ∧
    IsExtreme ℝ (child v a i) (child v a i ∩ child v a j) ∧
    IsExtreme ℝ (child v a j) (child v a i ∩ child v a j) := by
  rw [child_inter hv]
  obtain ⟨cv, left, right⟩ := shared hi hj
  exact ⟨cv.linear_image (evaluate v), eval_extreme hv (fun _ h => h.1) left,
    eval_extreme hv (fun _ h => h.1) right⟩

theorem shared_proper (hv : AffineIndependent ℝ v) (hi : 0 < a i) (hij : i ≠ j) :
    child v a i ∩ child v a j ⊂ child v a i := by
  classical
  rw [child_inter hv, child]
  exact ((eval_injective hv).image_ssubset_image_iff (fun _ h => h.1.1)
    (fun _ h => h.1)).mpr (proper hi hij)

theorem shared_vertices [DecidableEq ι] (hv : AffineIndependent ℝ v)
    (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) (hj : 0 < a j) (hij : i ≠ j) :
    child v a i ∩ child v a j = convexHull ℝ (replaced v a i '' ({j}ᶜ : Set ι)) := by
  rw [child_inter hv, shared_hull ha hi hj hij, LinearMap.image_convexHull,
    ← Set.image_comp, eval_new]

theorem tetrahedron_shared_dimension {p : Fin 4 → Fin 3 → ℝ} (hp : AffineIndependent ℝ p)
    {b : Fin 4 → ℝ} (hb : b ∈ stdSimplex ℝ (Fin 4))
    {k l : Fin 4} (hk : 0 < b k) (hl : 0 < b l) (hne : k ≠ l) :
    Module.finrank ℝ (vectorSpan ℝ (child p b k ∩ child p b l)) = 2 := by
  classical
  rw [shared_vertices hp hb hk hl hne, ← direction_affineSpan, affineSpan_convexHull,
    direction_affineSpan]
  have card : (Finset.univ.erase l).card = 2 + 1 := by simp
  have dim := (child_independent hp hb hk).finrank_vectorSpan_image_finset card
  have omit_l : (↑(Finset.univ.erase l) : Set (Fin 4)) = {l}ᶜ := by
    ext m
    simp
  rw [Finset.coe_image, omit_l] at dim
  exact dim

/- Restrictions to all old faces in the ambient vector space. -/

theorem trace (hv : AffineIndependent ℝ v) (a : ι → ℝ) (i : ι) (U : Set ι) :
    child v a i ∩ convexHull ℝ (v '' U) = evaluate v '' (cell a i ∩ face U) := by
  rw [← eval_face]
  exact ((eval_injective hv).image_inter (fun _ h => h.1) (fun _ h => h.1)).symm

theorem trace_on_child (hv : AffineIndependent ℝ v) (a : ι → ℝ) (i : ι) (U : Set ι) :
    IsExtreme ℝ (child v a i) (child v a i ∩ convexHull ℝ (v '' U)) := by
  rw [trace hv]
  exact eval_extreme hv (fun _ h => h.1) (trace_extreme a i U)

theorem trace_missing (hv : AffineIndependent ℝ v) (hi : 0 < a i)
    (miss : ¬ support a ⊆ U) :
    child v a i ∩ convexHull ℝ (v '' U) = convexHull ℝ (v '' (U \ {i})) := by
  rw [trace hv, trace_avoids hi miss, eval_face]

theorem trace_on_old_face (hv : AffineIndependent ℝ v) (hi : 0 < a i)
    (miss : ¬ support a ⊆ U) :
    IsExtreme ℝ (convexHull ℝ (v '' U)) (child v a i ∩ convexHull ℝ (v '' U)) := by
  rw [trace hv, ← eval_face]
  exact eval_extreme hv (fun _ h => h.1) (trace_avoids_shared hi miss)

theorem trace_unchanged (hv : AffineIndependent ℝ v) (miss : ¬ support a ⊆ U) :
    ∃ i ∈ support a, child v a i ∩ convexHull ℝ (v '' U) = convexHull ℝ (v '' U) := by
  obtain ⟨i, hi, eq⟩ := unchanged miss
  refine ⟨i, hi, ?_⟩
  rw [trace hv, eq, eval_face]

theorem trace_subdivided [DecidableEq ι] (hv : AffineIndependent ℝ v)
    (ha : a ∈ stdSimplex ℝ ι) (hi : 0 < a i) (inside : support a ⊆ U) :
    child v a i ∩ convexHull ℝ (v '' U) = convexHull ℝ (replaced v a i '' U) := by
  rw [trace hv, trace_contains ha hi inside, LinearMap.image_convexHull,
    ← Set.image_comp, eval_new]

#print axioms eval_injective
#print axioms eval_face
#print axioms eval_simplex
#print axioms cover_hull
#print axioms child_hull
#print axioms child_independent
#print axioms tetrahedron_span
#print axioms eval_extreme
#print axioms child_inter
#print axioms shared_face
#print axioms shared_proper
#print axioms shared_vertices
#print axioms tetrahedron_shared_dimension
#print axioms trace_on_child
#print axioms trace_missing
#print axioms trace_on_old_face
#print axioms trace_unchanged
#print axioms trace_subdivided

end
end PolyHex.StellarMap
