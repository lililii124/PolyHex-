import Projection
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.LinearAlgebra.Basis.Basic

/-!
  Real projective maps fixed by weighted homogeneous frames (§4.4).
  Both tetrahedra and square-based pyramids use the same linear equivalence
  between two bases. The fourth base vertex of a pyramid is forced by
  the homogeneous dependence of the other four frame points.
-/

namespace PolyHex.Frame
noncomputable section
open Set
open Projection (X H Hom F D PositiveOn)
open RealWeights (lift project lift_coord lift_last)

abbrev Four := Fin 4
abbrev Five := Fin 5

/-- Independently scaling the target basis by nonzero weights gives an actual
    linear equivalence, including its inverse. -/
def weightedEquiv (B C : Basis Four ℝ H) (w : Four → ℝ) (hw : ∀ i, 0 < w i) :
    H ≃ₗ[ℝ] H :=
  B.equiv (C.unitsSMul (fun i => Units.mk0 (w i) (hw i).ne')) (Equiv.refl Four)

theorem weightedEquiv_apply (B C : Basis Four ℝ H) (w : Four → ℝ)
    (hw : ∀ i, 0 < w i) (i : Four) :
    weightedEquiv B C w hw (B i) = w i • C i := by
  rw [weightedEquiv, Basis.equiv_apply, Basis.unitsSMul_apply, Units.smul_def]
  rfl

/-- The last coordinate enforces zero sum of the coefficients. -/
theorem lift_independent {ι : Type*} {p : ι → X} (hp : AffineIndependent ℝ p) :
    LinearIndependent ℝ (fun i => lift (p i)) := by
  refine linearIndependent_iff'.mpr ?_
  intro s w hw
  have hsum : s.sum w = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, lift_last, smul_eq_mul, mul_one, Pi.zero_apply]
      using congrFun hw 3
  have hvec : ∑ i ∈ s, w i • p i = 0 := by
    funext j
    simpa only [Finset.sum_apply, Pi.smul_apply, lift_coord, Pi.zero_apply]
      using congrFun hw j.castSucc
  exact affineIndependent_iff.mp hp s w hsum hvec

/-- All the coordinate and hull conclusions needed to apply Projection. -/
structure Realizes {ι : Type*} (M : Hom) (p q : ι → X) (w : ι → ℝ) : Prop where
  injective : Function.Injective M
  weights : ∀ i, 0 < w i
  homogeneous : ∀ i, M (lift (p i)) = w i • lift (q i)
  denominators : ∀ i, D M (p i) = w i
  vertices : ∀ i, F M (p i) = q i
  positive : PositiveOn M (convexHull ℝ (range p))
  hull : F M '' convexHull ℝ (range p) = convexHull ℝ (range q)

theorem realizes_of_equiv {ι : Type*} (e : H ≃ₗ[ℝ] H) (p q : ι → X) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (he : ∀ i, e (lift (p i)) = w i • lift (q i)) :
    Realizes e.toLinearMap p q w := by
  have hd (i : ι) : D e.toLinearMap (p i) = w i := by
    change e (lift (p i)) 3 = _
    rw [he, Pi.smul_apply, lift_last, smul_eq_mul, mul_one]
  have hv (i : ι) : F e.toLinearMap (p i) = q i := by
    funext j
    change e (lift (p i)) j.castSucc / D e.toLinearMap (p i) = _
    rw [he, hd, Pi.smul_apply, smul_eq_mul, lift_coord, mul_div_cancel_left₀ _ (hw i).ne']
  have hp : PositiveOn e.toLinearMap (range p) := by
    rintro _ ⟨i,rfl⟩
    rw [hd]
    exact hw i
  refine ⟨e.injective,hw,he,hd,hv,Projection.positive_convexHull hp,?_⟩
  have hcomp : F e.toLinearMap ∘ p = q := funext hv
  rw [Projection.image_convexHull hp, ← range_comp, hcomp]

theorem Realizes.inverse {ι : Type*} {e : H ≃ₗ[ℝ] H} {p q : ι → X} {w : ι → ℝ}
    (h : Realizes e.toLinearMap p q w) :
    Realizes e.symm.toLinearMap q p (fun i => (w i)⁻¹) := by
  refine realizes_of_equiv _ _ _ _ (fun i => inv_pos.mpr (h.weights i)) ?_
  intro i
  apply e.injective
  rw [LinearEquiv.apply_symm_apply, map_smul]
  have hi : e (lift (p i)) = w i • lift (q i) := h.homogeneous i
  rw [hi, inv_smul_smul₀ (h.weights i).ne']

/-- Four affinely independent points give a basis in four homogeneous coordinates. -/
def homogeneousBasis (p : Four → X) (hp : AffineIndependent ℝ p) : Basis Four ℝ H :=
  basisOfLinearIndependentOfCardEqFinrank (lift_independent hp)
    (Module.finrank_pi ℝ (ι := Four)).symm

theorem homogeneousBasis_apply (p : Four → X) (hp : AffineIndependent ℝ p) (i : Four) :
    homogeneousBasis p hp i = lift (p i) := by
  rw [homogeneousBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

def tetraMap (p q : Four → X) (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q)
    (w : Four → ℝ) (hw : ∀ i, 0 < w i) : H ≃ₗ[ℝ] H :=
  weightedEquiv (homogeneousBasis p hp) (homogeneousBasis q hq) w hw

theorem tetrahedron (p q : Four → X) (hp : AffineIndependent ℝ p) (hq : AffineIndependent ℝ q)
    (w : Four → ℝ) (hw : ∀ i, 0 < w i) :
    Realizes (tetraMap p q hp hq w hw).toLinearMap p q w := by
  apply realizes_of_equiv _ _ _ _ hw
  intro i
  have h := weightedEquiv_apply (homogeneousBasis p hp) (homogeneousBasis q hq) w hw i
  rw [homogeneousBasis_apply, homogeneousBasis_apply] at h
  exact h

/-- The apex is index 4. The first three base corners and the apex form the frame. -/
def framePart {α : Type*} (p : Five → α) : Four → α := ![p 0, p 1, p 2, p 4]

def apexWeight (w : Four → ℝ) (a : ℝ) : Five → ℝ := ![w 0, w 1, w 2, w 3, a]

structure Balanced (q : Five → X) (w : Four → ℝ) : Prop where
  positive : ∀ i, 0 < w i
  even_sum : w 0 + w 2 = 1
  odd_sum : w 1 + w 3 = 1
  diagonal : w 0 • lift (q 0) + w 2 • lift (q 2) =
    w 1 • lift (q 1) + w 3 • lift (q 3)

private theorem lift_combination (x y : X) {a b : ℝ} (h : a + b = 1) :
    lift (a • x + b • y) = a • lift x + b • lift y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change lift _ 3 = a * lift x 3 + b * lift y 3
    rw [lift_last, lift_last, lift_last, mul_one, mul_one, h]
  · simp only [lift_coord, Pi.add_apply, Pi.smul_apply]

theorem diagonal_weights {q : Five → X}
    (h : (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty) :
    ∃ w : Four → ℝ, Balanced q w := by
  obtain ⟨x, ⟨a,c,ha,hc,hac,hx⟩, ⟨b,d,hb,hd,hbd,hy⟩⟩ := h
  refine ⟨![a,b,c,d], ?_, hac, hbd, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
    · exact hd
  · change a • lift (q 0) + c • lift (q 2) = b • lift (q 1) + d • lift (q 3)
    rw [← lift_combination _ _ hac, ← lift_combination _ _ hbd, hx, hy]

/-- The square relation holds more generally for any parallelogram. -/
theorem lift_parallelogram {p : Five → X} (h : p 0 + p 2 = p 1 + p 3) :
    lift (p 0) + lift (p 2) = lift (p 1) + lift (p 3) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change lift (p 0) 3 + lift (p 2) 3 = lift (p 1) 3 + lift (p 3) 3
    simp only [lift_last]
  · simp only [Pi.add_apply, lift_coord]
    exact congrFun h j

theorem missing_corner {p q : Five → X} {w : Four → ℝ} {M : Hom}
    (hp : p 0 + p 2 = p 1 + p 3) (hw : Balanced q w)
    (h₀ : M (lift (p 0)) = w 0 • lift (q 0))
    (h₁ : M (lift (p 1)) = w 1 • lift (q 1))
    (h₂ : M (lift (p 2)) = w 2 • lift (q 2)) :
    M (lift (p 3)) = w 3 • lift (q 3) := by
  have he := congrArg M (lift_parallelogram hp)
  rw [map_add, map_add, h₀, h₁, h₂, hw.diagonal] at he
  exact add_left_cancel he.symm

private theorem apex_positive {q : Five → X} {w : Four → ℝ} (hw : Balanced q w)
    {a : ℝ} (ha : 0 < a) : ∀ i, 0 < apexWeight w a i := by
  intro i
  fin_cases i
  · exact hw.positive 0
  · exact hw.positive 1
  · exact hw.positive 2
  · exact hw.positive 3
  · exact ha

private theorem frame_positive {v : Five → ℝ} (hv : ∀ i, 0 < v i) :
    ∀ i, 0 < framePart v i := by
  intro i
  fin_cases i
  · exact hv 0
  · exact hv 1
  · exact hv 2
  · exact hv 4

def pyramidMap (p q : Five → X) (hp : AffineIndependent ℝ (framePart p))
    (hq : AffineIndependent ℝ (framePart q)) {w : Four → ℝ} (hw : Balanced q w)
    (a : ℝ) (ha : 0 < a) : H ≃ₗ[ℝ] H :=
  tetraMap (framePart p) (framePart q) hp hq (framePart (apexWeight w a))
    (frame_positive (apex_positive hw ha))

theorem pyramid (p q : Five → X) (hp : AffineIndependent ℝ (framePart p))
    (hq : AffineIndependent ℝ (framePart q)) (hs : p 0 + p 2 = p 1 + p 3)
    {w : Four → ℝ} (hw : Balanced q w) (a : ℝ) (ha : 0 < a) :
    Realizes (pyramidMap p q hp hq hw a ha).toLinearMap p q (apexWeight w a) := by
  have h := tetrahedron (framePart p) (framePart q) hp hq (framePart (apexWeight w a))
    (frame_positive (apex_positive hw ha))
  apply realizes_of_equiv _ _ _ _ (apex_positive hw ha)
  intro i
  fin_cases i
  · exact h.homogeneous 0
  · exact h.homogeneous 1
  · exact h.homogeneous 2
  · exact missing_corner (M := (pyramidMap p q hp hq hw a ha).toLinearMap) hs hw
      (h.homogeneous 0) (h.homogeneous 1) (h.homogeneous 2)
  · exact h.homogeneous 3

theorem pyramid_of_crossing (p q : Five → X) (hp : AffineIndependent ℝ (framePart p))
    (hq : AffineIndependent ℝ (framePart q)) (hs : p 0 + p 2 = p 1 + p 3)
    (hc : (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty)
    (a : ℝ) (ha : 0 < a) :
    ∃ (w : Four → ℝ) (e : H ≃ₗ[ℝ] H), Balanced q w ∧
      Realizes e.toLinearMap p q (apexWeight w a) := by
  obtain ⟨w,hw⟩ := diagonal_weights hc
  exact ⟨w,pyramidMap p q hp hq hw a ha,hw,pyramid p q hp hq hs hw a ha⟩

/- The numerical frames of the two reference cells. -/

def referenceTetra : Four → X :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![0,0,1]]

def referencePyramid : Five → X :=
  ![![-72,-72,0], ![72,-72,0], ![72,72,0], ![-72,72,0], ![0,0,72]]

private theorem four_test (p : Four → X) (test : ∀ w : Four → ℝ,
    w 0 + w 1 + w 2 + w 3 = 0 →
    (∀ i, w 0 * p 0 i + w 1 * p 1 i + w 2 * p 2 i + w 3 * p 3 i = 0) →
    ∀ j, w j = 0) : AffineIndependent ℝ p := by
  have hi : LinearIndependent ℝ (fun j => lift (p j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro w h
    rw [Fin.sum_univ_four] at h
    apply test w
    · simpa only [Pi.add_apply, Pi.smul_apply, lift_last, smul_eq_mul, mul_one, Pi.zero_apply]
        using congrFun h 3
    · intro i
      simpa only [Pi.add_apply, Pi.smul_apply, lift_coord, smul_eq_mul, Pi.zero_apply]
        using congrFun h i.castSucc
  apply affineIndependent_iff.mpr
  intro s w hsum hw
  apply linearIndependent_iff'.mp hi s w
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · change (∑ i ∈ s, w i • lift (p i)) 3 = 0
    simpa only [Finset.sum_apply, Pi.smul_apply, lift_last, smul_eq_mul, mul_one] using hsum
  · simpa only [Finset.sum_apply, Pi.smul_apply, lift_coord, Pi.zero_apply]
      using congrFun hw i

theorem referenceTetra_independent : AffineIndependent ℝ referenceTetra := by
  apply four_test
  intro w hs h i
  have hx := h 0
  have hy := h 1
  have hz := h 2
  simp [referenceTetra] at hx hy hz
  simp only [hz, zero_mul, add_zero] at hx
  fin_cases i
  · change w 0 = 0
    linarith only [hs,hx,hy,hz]
  · change w 1 = 0
    linarith only [hs,hx,hy,hz]
  · change w 2 = 0
    linarith only [hs,hx,hy,hz]
  · change w 3 = 0
    linarith only [hs,hx,hy,hz]

theorem referencePyramid_independent : AffineIndependent ℝ (framePart referencePyramid) := by
  apply four_test
  intro w hs h i
  have hx := h 0
  have hy := h 1
  have hz := h 2
  simp [referencePyramid, framePart] at hx hy hz
  fin_cases i
  · change w 0 = 0
    linarith only [hs,hx,hy,hz]
  · change w 1 = 0
    linarith only [hs,hx,hy,hz]
  · change w 2 = 0
    linarith only [hs,hx,hy,hz]
  · change w 3 = 0
    linarith only [hs,hx,hy,hz]

theorem referencePyramid_diagonals :
    referencePyramid 0 + referencePyramid 2 = referencePyramid 1 + referencePyramid 3 := by
  funext i
  fin_cases i <;> simp [referencePyramid]

theorem from_reference_tetra (q : Four → X) (hq : AffineIndependent ℝ q)
    (w : Four → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ e : H ≃ₗ[ℝ] H, Realizes e.toLinearMap referenceTetra q w :=
  ⟨_, tetrahedron referenceTetra q referenceTetra_independent hq w hw⟩

theorem from_reference_pyramid (q : Five → X) (hq : AffineIndependent ℝ (framePart q))
    (hc : (openSegment ℝ (q 0) (q 2) ∩ openSegment ℝ (q 1) (q 3)).Nonempty)
    (a : ℝ) (ha : 0 < a) :
    ∃ (w : Four → ℝ) (e : H ≃ₗ[ℝ] H), Balanced q w ∧
      Realizes e.toLinearMap referencePyramid q (apexWeight w a) :=
  pyramid_of_crossing _ _ referencePyramid_independent hq referencePyramid_diagonals hc a ha

/- Rescaling a whole chart reconciles one common vertex. -/

def rescale (e : H ≃ₗ[ℝ] H) (r : ℝ) (hr : 0 < r) : H ≃ₗ[ℝ] H :=
  e.trans (LinearEquiv.smulOfUnit (Units.mk0 r hr.ne'))

theorem rescale_apply (e : H ≃ₗ[ℝ] H) (r : ℝ) (hr : 0 < r) (u : H) :
    rescale e r hr u = r • e u := rfl

theorem rescale_projection (e : H ≃ₗ[ℝ] H) (r : ℝ) (hr : 0 < r) (x : X) :
    F (rescale e r hr).toLinearMap x = F e.toLinearMap x := by
  funext j
  change (r * e (lift x) j.castSucc) / (r * e (lift x) 3) = _
  rw [mul_div_mul_left _ _ hr.ne']
  rfl

theorem Realizes.rescaled {ι : Type*} {e : H ≃ₗ[ℝ] H} {p q : ι → X} {w : ι → ℝ}
    (h : Realizes e.toLinearMap p q w) (r : ℝ) (hr : 0 < r) :
    Realizes (rescale e r hr).toLinearMap p q (fun i => r * w i) := by
  refine realizes_of_equiv _ _ _ _ (fun i => mul_pos hr (h.weights i)) ?_
  intro i
  have hi : e (lift (p i)) = w i • lift (q i) := h.homogeneous i
  rw [rescale_apply, hi, smul_smul]

theorem match_one_weight {ι : Type*} {e : H ≃ₗ[ℝ] H} {p q : ι → X} {w : ι → ℝ}
    (h : Realizes e.toLinearMap p q w) (i : ι) (a : ℝ) (ha : 0 < a) :
    ∃ (r : ℝ) (e' : H ≃ₗ[ℝ] H), 0 < r ∧
      Realizes e'.toLinearMap p q (fun j => r * w j) ∧ D e'.toLinearMap (p i) = a ∧
      ∀ x, F e'.toLinearMap x = F e.toLinearMap x := by
  have hr := div_pos ha (h.weights i)
  have h' := h.rescaled _ hr
  exact ⟨_,_,hr,h', (h'.denominators i).trans (div_mul_cancel₀ _ (h.weights i).ne'),
    rescale_projection _ _ hr⟩

/-- Reconcile two prescribed endpoint weight functions that overlap in at most
    one vertex. Give every remaining vertex the positive default weight one. -/
theorem path_weights {V : Type*} (s t : Set V) (w v : V → ℝ)
    (hw : ∀ x ∈ s, 0 < w x) (hv : ∀ x ∈ t, 0 < v x) (hoverlap : (s ∩ t).Subsingleton) :
    ∃ (r : ℝ) (u : V → ℝ), 0 < r ∧ (∀ x, 0 < u x) ∧
      (∀ x ∈ s, u x = w x) ∧ (∀ x ∈ t, u x = r * v x) := by
  classical
  have h : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ s ∩ t, w x = r * v x := by
    by_cases hst : (s ∩ t).Nonempty
    · obtain ⟨x,hx⟩ := hst
      refine ⟨w x / v x, div_pos (hw x hx.1) (hv x hx.2), ?_⟩
      intro y hy
      rw [hoverlap hy hx, div_mul_cancel₀ _ (hv x hx.2).ne']
    · exact ⟨1,one_pos,fun x hx => (hst ⟨x,hx⟩).elim⟩
  obtain ⟨r,hr,hc⟩ := h
  let u := fun x => if x ∈ s then w x else if x ∈ t then r * v x else 1
  refine ⟨r,u,hr,?_,?_,?_⟩
  · intro x
    unfold u
    split
    next h => exact hw x h
    next =>
      split
      next h => exact mul_pos hr (hv x h)
      next => exact one_pos
  · intro x hx
    exact if_pos hx
  · intro x hx
    by_cases hs : x ∈ s
    · exact (if_pos hs).trans (hc x ⟨hs,hx⟩)
    · simp only [u, if_neg hs, if_pos hx]

#print axioms weightedEquiv_apply
#print axioms lift_independent
#print axioms realizes_of_equiv
#print axioms Realizes.inverse
#print axioms homogeneousBasis_apply
#print axioms tetrahedron
#print axioms diagonal_weights
#print axioms lift_parallelogram
#print axioms missing_corner
#print axioms pyramid
#print axioms pyramid_of_crossing
#print axioms referenceTetra_independent
#print axioms referencePyramid_independent
#print axioms referencePyramid_diagonals
#print axioms from_reference_tetra
#print axioms from_reference_pyramid
#print axioms rescale_apply
#print axioms rescale_projection
#print axioms Realizes.rescaled
#print axioms match_one_weight
#print axioms path_weights

end
end PolyHex.Frame
