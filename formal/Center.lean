import Rational
import Assembly

/-!
# Canonical centers of finite vertex sets

A uniform average depends only on the set. Its strictly positive weights
allow extension even from a signed affine combination. This also proves
that the center is outside the affine span of each proper face.
-/

namespace PolyHex.Center
open Cubical Prescribed Set
noncomputable section
variable {V E : Set X}

def uniform (I : Type) [Fintype I] := Rational.normalize (fun _ : I => (1 : ℝ))

/-- The value at an infinite set is unused. All geometric statements have
    explicit finiteness and nonemptiness hypotheses. -/
def mean (V : Set X) : X := by
  classical
  exact if h : V.Finite then
    letI := h.fintype
    StellarMap.evaluate (fun x : V => x.val) (uniform V)
  else 0

theorem mean_eq [Fintype V] :
    mean V = StellarMap.evaluate (fun x : V => x.val) (uniform V) := by
  classical
  have h : V.Finite := Set.toFinite V
  unfold mean
  rw [dif_pos h]
  have same : h.fintype = (inferInstance : Fintype V) := Subsingleton.elim _ _
  rw [same]

theorem uniform_spec (I : Type) [Fintype I] [Nonempty I] :
    Rational.Coords (uniform I) ∧ uniform I ∈ stdSimplex ℝ I ∧ ∀ i, 0 < uniform I i := by
  obtain ⟨_,rat,mem,pos⟩ := Rational.normalization (w := fun _ : I => (1 : ℝ))
    (fun _ => Rational.Scalar.one) (fun _ => zero_le_one) ⟨Classical.arbitrary I,one_pos⟩
  exact ⟨rat,mem,fun i => (pos i).mpr one_pos⟩

theorem mean_formula [Fintype V] :
    mean V = (Fintype.card V : ℝ)⁻¹ • ∑ x : V, (x.val : X) := by
  rw [mean_eq, StellarMap.evaluate_apply, Finset.smul_sum]
  simp [uniform, Rational.normalize]

theorem mem (fin : V.Finite) (ne : V.Nonempty) : mean V ∈ convexHull ℝ V := by
  letI := fin.fintype
  letI := ne.to_subtype
  have hull := StellarMap.eval_simplex (fun x : V => x.val)
  rw [Subtype.range_val] at hull
  rw [mean_eq, ← hull]
  exact ⟨_, (uniform_spec V).2.1, rfl⟩

theorem rational (fin : V.Finite) (ne : V.Nonempty)
    (rat : ∀ x ∈ V, RationalPoint x) : RationalPoint (mean V) := by
  letI := fin.fintype
  letI := ne.to_subtype
  rw [mean_eq]
  exact Rational.eval_point (fun x => rat x.val x.property) (uniform_spec V).1

/-- No sign condition on the coordinates of y is needed. -/
theorem extend_weights {I : Type} [Fintype I] {p y : I → ℝ}
    (hp : p ∈ stdSimplex ℝ I) (pos : ∀ i, 0 < p i) (sum : ∑ i, y i = 1) :
    ∃ w ∈ stdSimplex ℝ I, p ∈ openSegment ℝ y w := by
  let U := {t : ℝ | t < 1 ∧ ∀ i, t * y i < p i}
  have op : IsOpen U := by
    change IsOpen (Iio (1 : ℝ) ∩ {t : ℝ | ∀ i, t * y i < p i})
    rw [Set.setOf_forall]
    exact isOpen_Iio.inter (isOpen_iInter_of_finite (fun i =>
      isOpen_lt (continuous_id.mul continuous_const) continuous_const))
  have zero : (0 : ℝ) ∈ U := ⟨zero_lt_one, fun i => by rw [zero_mul]; exact pos i⟩
  obtain ⟨ε,hε,ball⟩ := Metric.isOpen_iff.mp op 0 zero
  let t := ε / 2
  have tpos : 0 < t := half_pos hε
  have ht : t ∈ U := by
    apply ball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos tpos]
    exact half_lt_self hε
  have rest := sub_pos.mpr ht.1
  let w := fun i => (p i - t * y i) / (1 - t)
  refine ⟨w, ⟨fun i => div_nonneg (sub_nonneg.mpr (ht.2 i).le) rest.le, ?_⟩,
    ⟨t,1-t,tpos,rest,add_sub_cancel _ _,?_⟩⟩
  · unfold w
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hp.2,
      sum, mul_one, div_self rest.ne']
  · funext i
    simp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_div_cancel₀ _ rest.ne', add_sub_cancel]

theorem extend_span (fin : V.Finite) (ne : V.Nonempty) {y : X}
    (hy : y ∈ affineSpan ℝ V) :
    ∃ w ∈ convexHull ℝ V, mean V ∈ openSegment ℝ y w := by
  letI := fin.fintype
  letI := ne.to_subtype
  let f := fun x : V => x.val
  have ran : range f = V := Subtype.range_val
  have hs : y ∈ affineSpan ℝ (range f) := by rw [ran]; exact hy
  obtain ⟨b, sum, eq⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hs
  rw [Finset.affineCombination_eq_linear_combination _ _ _ sum] at eq
  change y = StellarMap.evaluate f b at eq
  obtain ⟨_,mass,pos⟩ := uniform_spec V
  obtain ⟨q,hq,α,β,ha,hb,total,comb⟩ := extend_weights mass pos sum
  refine ⟨StellarMap.evaluate f q, ?_, ⟨α,β,ha,hb,total,?_⟩⟩
  · have hull := StellarMap.eval_simplex f
    rw [ran] at hull
    rw [← hull]
    exact ⟨q,hq,rfl⟩
  · rw [eq, ← map_smul, ← map_smul, ← map_add, comb]
    exact mean_eq.symm

theorem extend (fin : V.Finite) (ne : V.Nonempty) {y : X} (hy : y ∈ convexHull ℝ V) :
    ∃ w ∈ convexHull ℝ V, mean V ∈ openSegment ℝ y w :=
  extend_span fin ne (convexHull_subset_affineSpan V hy)

theorem radial (fin : V.Finite) (ne : V.Nonempty) :
    Gluing.Radial Assembly.seg (convexHull ℝ V) (mean V) :=
  ⟨mem fin ne, fun _ hy => Or.inr (extend fin ne hy)⟩

theorem not_proper (fin : V.Finite) (ne : V.Nonempty)
    (h : ProperFace (convexHull ℝ V) E) : mean V ∉ E := by
  intro hit
  obtain ⟨_,neq,_,ex⟩ := h
  apply neq
  refine Set.Subset.antisymm ex.1 ?_
  intro y hy
  obtain ⟨w,hw,seg⟩ := extend fin ne hy
  exact (ex.2 hy hw hit seg).1

theorem inside (fin : V.Finite) (ne : V.Nonempty)
    (h : (interior (convexHull ℝ V)).Nonempty) : mean V ∈ interior (convexHull ℝ V) := by
  obtain ⟨y,hy⟩ := h
  obtain ⟨w,hw,seg⟩ := extend fin ne (interior_subset hy)
  exact (convex_convexHull ℝ V).openSegment_interior_self_subset_interior hy hw seg

/-- Any point of an affine span is already in the span of a finite subset. -/
theorem finite_span {y : X} (hy : y ∈ affineSpan ℝ E) :
    ∃ W ⊆ E, W.Finite ∧ W.Nonempty ∧ y ∈ affineSpan ℝ W := by
  classical
  have hs : y ∈ affineSpan ℝ (range (fun x : E => x.val)) := by
    rw [Subtype.range_val]
    exact hy
  obtain ⟨s,w,sum,eq⟩ := eq_affineCombination_of_mem_affineSpan hs
  let f := fun x : ↥s => x.val.val
  let u := fun x : ↥s => w x.val
  have mass : ∑ x, u x = 1 := (s.sum_attach w).trans sum
  have expr : y = Finset.univ.affineCombination ℝ f u := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ mass]
    rw [Finset.affineCombination_eq_linear_combination _ _ _ sum] at eq
    exact eq.trans (s.sum_attach (fun x => w x • x.val)).symm
  have inSpan : y ∈ affineSpan ℝ (range f) := by
    rw [expr]
    exact affineCombination_mem_affineSpan mass f
  refine ⟨range f, ?_, Set.finite_range f, (affineSpan_nonempty ℝ).mp ⟨y,inSpan⟩, inSpan⟩
  rintro _ ⟨x,rfl⟩
  exact x.val.property

theorem face_span {C : Set X} (cv : Convex ℝ E) (ex : IsExtreme ℝ C E)
    {x : X} (hx : x ∈ C) (span : x ∈ affineSpan ℝ E) : x ∈ E := by
  obtain ⟨W,sub,fin,ne,hs⟩ := finite_span span
  have incl := convexHull_min sub cv
  obtain ⟨w,hw,seg⟩ := extend_span fin ne hs
  exact (ex.2 hx (ex.1 (incl hw)) (incl (mem fin ne)) seg).1

theorem not_span (fin : V.Finite) (ne : V.Nonempty)
    (h : ProperFace (convexHull ℝ V) E) : mean V ∉ affineSpan ℝ E :=
  fun hit => not_proper fin ne h (face_span h.2.2.1 h.2.2.2 (mem fin ne) hit)

#print axioms mean_formula
#print axioms mem
#print axioms rational
#print axioms extend_span
#print axioms extend
#print axioms radial
#print axioms not_proper
#print axioms inside
#print axioms face_span
#print axioms not_span

end
end PolyHex.Center
