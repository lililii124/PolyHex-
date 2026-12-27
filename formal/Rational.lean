import Prescribed
import RealWeights
import StellarMap
import Frame

/-!
# Rational choices and rational transport in the real model

The scalar predicate uses the same rational casts as Prescribed.RationalPoint.
Open constraints may couple several point choices. Barycentric normalization
retains the positive support, and homogeneous transport uses the actual
linear maps of RealWeights and Frame.
-/

namespace PolyHex.Rational
open Prescribed RealWeights Set
noncomputable section

variable {I : Type*}

def Scalar (x : ℝ) := ∃ q : ℚ, (q : ℝ) = x
def Coords (x : I → ℝ) := ∀ i, Scalar (x i)

theorem Scalar.zero : Scalar 0 := ⟨0, Rat.cast_zero⟩
theorem Scalar.one : Scalar 1 := ⟨1, Rat.cast_one⟩

theorem Scalar.add {x y : ℝ} (hx : Scalar x) (hy : Scalar y) : Scalar (x + y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p+q, Rat.cast_add p q⟩

theorem Scalar.sub {x y : ℝ} (hx : Scalar x) (hy : Scalar y) : Scalar (x - y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p-q, Rat.cast_sub p q⟩

theorem Scalar.mul {x y : ℝ} (hx : Scalar x) (hy : Scalar y) : Scalar (x * y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p*q, Rat.cast_mul p q⟩

theorem Scalar.div {x y : ℝ} (hx : Scalar x) (hy : Scalar y) : Scalar (x / y) := by
  obtain ⟨p,rfl⟩ := hx
  obtain ⟨q,rfl⟩ := hy
  exact ⟨p/q, Rat.cast_div p q⟩

theorem scalar_sum [Fintype I] {x : I → ℝ} (h : Coords x) : Scalar (∑ i, x i) := by
  choose q hq using h
  exact ⟨∑ i, q i, (Rat.cast_sum _ q).trans (Finset.sum_congr rfl (fun i _ => hq i))⟩

theorem scalar_list {f : I → ℝ} (h : ∀ i, Scalar (f i)) (xs : List I) :
    Scalar (xs.map f).sum := by
  induction xs with
  | nil => exact Scalar.zero
  | cons i xs ih => exact (h i).add ih

theorem approx (x : Point) {ε : ℝ} (he : 0 < ε) :
    ∃ y : Point, RationalPoint y ∧ dist y x < ε := by
  have ex (j : Fin 3) : ∃ q : ℚ, dist (q : ℝ) (x j) < ε := by
    obtain ⟨q, lo, hi⟩ := exists_rat_btwn (show x j - ε < x j + ε by linarith)
    refine ⟨q, ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  choose q close using ex
  exact ⟨fun j => (q j : ℝ), fun j => ⟨q j, rfl⟩, (dist_pi_lt_iff he).mpr close⟩

theorem open_choice {U : Set Point} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, RationalPoint y := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε, he, sub⟩ := Metric.isOpen_iff.mp ho x hx
  obtain ⟨y,hy,near⟩ := approx x he
  exact ⟨y, sub near, hy⟩

theorem rational_dense : Dense {x : Point | RationalPoint x} :=
  dense_iff_inter_open.mpr (fun _ ho hne => open_choice ho hne)

/-- A single open condition on the entire configuration can constrain
    several vertices jointly. -/
theorem simultaneous [Fintype I] {U : Set (I → Point)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ y ∈ U, ∀ i, RationalPoint (y i) := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨ε, he, sub⟩ := Metric.isOpen_iff.mp ho x hx
  choose y hy near using fun i => approx (x i) he
  exact ⟨y, sub ((dist_pi_lt_iff he).mpr near), hy⟩

def normalize [Fintype I] (w : I → ℝ) := fun i => w i / ∑ k, w k

theorem normalization [Fintype I] {w : I → ℝ} (hw : Coords w)
    (nonneg : ∀ i, 0 ≤ w i) (active : ∃ i, 0 < w i) :
    0 < ∑ k, w k ∧ Coords (normalize w) ∧ normalize w ∈ stdSimplex ℝ I ∧
    ∀ i, 0 < normalize w i ↔ 0 < w i := by
  obtain ⟨i,hi⟩ := active
  have pos : 0 < ∑ k, w k :=
    Finset.sum_pos' (fun j _ => nonneg j) ⟨i, Finset.mem_univ _, hi⟩
  refine ⟨pos, fun j => (hw j).div (scalar_sum hw), ⟨fun j => div_nonneg (nonneg j) pos.le,
    ?_⟩, fun j => ?_⟩
  · unfold normalize
    rw [← Finset.sum_div, div_self pos.ne']
  · rw [normalize, lt_div_iff₀ pos, zero_mul]

theorem eval_point [Fintype I] {v : I → Point} {b : I → ℝ}
    (hv : ∀ i, RationalPoint (v i)) (hb : Coords b) :
    RationalPoint (StellarMap.evaluate v b) := by
  intro j
  rw [StellarMap.evaluate_apply, Finset.sum_apply]
  exact scalar_sum (x := fun i => b i * v i j) (fun i => (hb i).mul (hv i j))

theorem positive_combination [Fintype I] {v : I → Point} {w : I → ℝ}
    (hv : ∀ i, RationalPoint (v i)) (hw : Coords w) (nonneg : ∀ i, 0 ≤ w i)
    (active : ∃ i, 0 < w i) :
    RationalPoint (StellarMap.evaluate v (normalize w)) ∧
    StellarMap.evaluate v (normalize w) ∈ convexHull ℝ (range v) := by
  obtain ⟨_,rat,simplex,_⟩ := normalization hw nonneg active
  refine ⟨eval_point hv rat, ?_⟩
  rw [← StellarMap.eval_simplex]
  exact ⟨_,simplex,rfl⟩

theorem weighted {v : I → Point} {b w : I → ℝ} {xs : List I}
    (hv : ∀ i, RationalPoint (v i)) (hb : Coords b) (hw : Coords w)
    (positive : ∀ i, 0 < w i) (nonneg : ∀ i, 0 ≤ b i) (active : ∃ i ∈ xs, 0 < b i) :
    0 < (xs.map (fun i => w i * b i)).sum ∧ RationalPoint (weightedPoint v b w xs) := by
  have rat (i : I) := (hw i).mul (hb i)
  refine ⟨(raw_last v b w xs) ▸ raw_positive v positive nonneg active, ?_⟩
  intro j
  exact (scalar_list (fun i => (rat i).mul (hv i j)) xs).div (scalar_list rat xs)

theorem lift_rat {x : Point} (hx : RationalPoint x) : Coords (lift x) := by
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · change Scalar (lift x 3)
    rw [lift_last]
    exact Scalar.one
  · rw [lift_coord]
    exact hx j

theorem project_rat {x : HPoint} (hx : Coords x) : RationalPoint (project x) :=
  fun j => (hx j.castSucc).div (hx 3)

/-- All sixteen entries of the standard coordinate matrix are rational. -/
def RationalMap (M : MatrixMap) := ∀ i j, Scalar (LinearMap.toMatrix' M i j)

theorem basis_rat (i : Fin 4) : Coords (Pi.basisFun ℝ (Fin 4) i) := by
  intro j
  rw [Pi.basisFun_apply, Pi.single_apply]
  split
  · exact Scalar.one
  · exact Scalar.zero

theorem matrix_iff (M : MatrixMap) :
    RationalMap M ↔ ∀ k, Coords (M (Pi.basisFun ℝ (Fin 4) k)) := by
  have single (k : Fin 4) : (Pi.single k 1 : HPoint) =
      fun j => if j = k then 1 else 0 := by
    funext j
    exact Pi.single_apply _ _ _
  simp only [RationalMap, Coords, Pi.basisFun_apply, LinearMap.toMatrix'_apply,
    single]
  constructor
  · intro h k j
    exact h j k
  · intro h j k
    exact h k j

theorem combination {w : Fin 4 → ℝ} {v : Fin 4 → HPoint}
    (hw : Coords w) (hv : ∀ k, Coords (v k)) : Coords (∑ k, w k • v k) := by
  intro i
  rw [Finset.sum_apply]
  exact scalar_sum (x := fun k => w k * v k i) (fun k => (hw k).mul (hv k i))

theorem transform {M : MatrixMap} (hM : RationalMap M) {x : HPoint}
    (hx : Coords x) : Coords (M x) := by
  have eq : ∑ k, x k • Pi.basisFun ℝ (Fin 4) k = x := by
    funext i
    simp [Finset.sum_apply, Pi.basisFun_apply, Pi.single_apply]
  rw [← eq, map_sum]
  simp only [map_smul]
  exact combination hx ((matrix_iff M).mp hM)

theorem projective {M : MatrixMap} (hM : RationalMap M) {x : Point} (hx : RationalPoint x) :
    Scalar (denominator M x) ∧ RationalPoint (RealWeights.image M x) := by
  have h := transform hM (lift_rat hx)
  exact ⟨h 3, project_rat h⟩

theorem reference {M : MatrixMap} (hM : RationalMap M) {u : I → Point}
    (hu : ∀ i, RationalPoint (u i)) {w : I → ℝ} (hw : Coords w)
    {c : ℝ} (hc : Scalar c) (pos : ∀ i, 0 < denominator M (u i))
    (positive : ∀ i, 0 < w i) (cp : 0 < c) :
    Coords (referenceWeights M u w c) ∧ ∀ i, 0 < referenceWeights M u w c i :=
  ⟨fun i => (hc.mul (hw i)).div (projective hM (hu i)).1,
   fun i => div_pos (mul_pos cp (positive i)) (pos i)⟩

theorem compose {M N : MatrixMap} (hM : RationalMap M) (hN : RationalMap N) :
    RationalMap (M.comp N) :=
  (matrix_iff _).mpr (fun k => transform hM (transform hN (basis_rat k)))

/- Descent of the homogeneous basis to the rational vector space.
   This also covers the inverse transformations, without imposing
   rationality of the inverse as a separate hypothesis. -/

abbrev QVec := Fin 4 → ℚ
def extend (x : QVec) : HPoint := fun j => (x j : ℝ)

theorem from_rat {x : HPoint} (h : Coords x) : ∃ q, extend q = x := by
  choose q hq using h
  exact ⟨q, funext hq⟩

theorem extend_combination (b : Fin 4 → QVec) (w : QVec) :
    extend (∑ k, w k • b k) = ∑ k, (w k : ℝ) • extend (b k) := by
  funext i
  simp only [extend, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Rat.cast_sum, Rat.cast_mul]

theorem descend_basis {b : Fin 4 → QVec}
    (h : LinearIndependent ℝ (fun k => extend (b k))) : LinearIndependent ℚ b := by
  apply Fintype.linearIndependent_iff.mpr
  intro w eq k
  have zero : ∑ j, (w j : ℝ) • extend (b j) = 0 := by
    rw [← extend_combination, eq]
    funext j
    exact Rat.cast_zero
  have cast := Fintype.linearIndependent_iff.mp h (fun j => (w j : ℝ)) zero k
  exact Rat.cast_injective (α := ℝ) (cast.trans Rat.cast_zero.symm)

theorem rational_coordinates {b : Fin 4 → HPoint} (ind : LinearIndependent ℝ b)
    (hb : ∀ k, Coords (b k)) {x : HPoint} (hx : Coords x) :
    ∃ w : QVec, ∑ k, (w k : ℝ) • b k = x := by
  choose q hq using fun k => from_rat (hb k)
  obtain ⟨u,hu⟩ := from_rat hx
  have h : LinearIndependent ℝ (fun k => extend (q k)) := by
    simp_rw [hq]
    exact ind
  let B : Basis (Fin 4) ℚ QVec :=
    basisOfLinearIndependentOfCardEqFinrank (descend_basis h)
      (Module.finrank_pi ℚ (ι := Fin 4)).symm
  have eq : ⇑B = q := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have rep := congrArg extend (B.sum_equivFun u)
  rw [eq, extend_combination, hu] at rep
  simp_rw [hq] at rep
  exact ⟨B.equivFun u, rep⟩

theorem map_from_basis {M : MatrixMap} {b : Fin 4 → HPoint} (ind : LinearIndependent ℝ b)
    (hb : ∀ k, Coords (b k)) (out : ∀ k, Coords (M (b k))) : RationalMap M := by
  apply (matrix_iff M).mpr
  intro k
  obtain ⟨w, hw⟩ := rational_coordinates ind hb (basis_rat k)
  rw [← hw, map_sum]
  simp only [map_smul]
  exact combination (w := fun j => (w j : ℝ)) (fun j => ⟨w j,rfl⟩) out

theorem inverse (e : HPoint ≃ₗ[ℝ] HPoint) (he : RationalMap e.toLinearMap) :
    RationalMap e.symm.toLinearMap := by
  have ind := (Pi.basisFun ℝ (Fin 4)).linearIndependent.map' e.toLinearMap
    (LinearMap.ker_eq_bot.mpr e.injective)
  refine map_from_basis ind ((matrix_iff _).mp he) ?_
  intro k
  change Coords (e.symm (e _))
  rw [e.symm_apply_apply]
  exact basis_rat k

theorem rational_frame {M : MatrixMap} {p q : Fin 4 → Point} {w : Fin 4 → ℝ}
    (hp : AffineIndependent ℝ p) (rp : ∀ k, RationalPoint (p k))
    (rq : ∀ k, RationalPoint (q k)) (rw : Coords w)
    (maps : ∀ k, M (lift (p k)) = w k • lift (q k)) : RationalMap M := by
  refine map_from_basis (Frame.lift_independent hp) (fun k => lift_rat (rp k)) ?_
  intro k
  rw [maps]
  exact fun i => (rw k).mul (lift_rat (rq k) i)

theorem tetrahedron {p q : Fin 4 → Point} (hp : AffineIndependent ℝ p)
    (hq : AffineIndependent ℝ q) (rp : ∀ k, RationalPoint (p k))
    (rq : ∀ k, RationalPoint (q k)) {w : Fin 4 → ℝ} (rw : Coords w) (hw : ∀ k, 0 < w k) :
    let e := Frame.tetraMap p q hp hq w hw
    RationalMap e.toLinearMap ∧ RationalMap e.symm.toLinearMap := by
  have f := Frame.tetrahedron p q hp hq w hw
  have h := rational_frame hp rp rq rw f.homogeneous
  exact ⟨h, inverse _ h⟩

/- The fourth base vertex is expressed in the frame 0,1,2,4.
   The two diagonal sums fix the common scale of the coefficients. -/

private theorem frame_points {p : Fin 5 → Point} (rp : ∀ k, RationalPoint (p k)) :
    ∀ k, RationalPoint (Frame.framePart p k) := by
  intro k
  fin_cases k
  · exact rp 0
  · exact rp 1
  · exact rp 2
  · exact rp 4

theorem diagonal_weights {q : Fin 5 → Point} (hq : AffineIndependent ℝ (Frame.framePart q))
    (rq : ∀ k, RationalPoint (q k)) {w : Fin 4 → ℝ} (hw : Frame.Balanced q w) :
    Coords w := by
  let b := fun k => lift (Frame.framePart q k)
  have ind : LinearIndependent ℝ b := Frame.lift_independent hq
  obtain ⟨c, rep⟩ := rational_coordinates ind
    (fun k => lift_rat (frame_points rq k)) (lift_rat (rq 3))
  let u : Fin 4 → ℝ := ![w 0, -w 1, w 2, 0]
  have comb : ∑ k, u k • b k = w 3 • lift (q 3) := by
    rw [Fin.sum_univ_four]
    change w 0 • lift (q 0) + (-w 1) • lift (q 1) + w 2 • lift (q 2) +
      (0 : ℝ) • lift (q 4) = _
    rw [zero_smul, add_zero, neg_smul, add_right_comm, hw.diagonal, add_comm,
      ← add_assoc, neg_add_cancel, zero_add]
  have diff : ∑ k, (w 3 * (c k : ℝ) - u k) • b k = 0 := by
    simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
      rep, comb, sub_self]
  have rel (k : Fin 4) : w 3 * (c k : ℝ) = u k :=
    sub_eq_zero.mp (Fintype.linearIndependent_iff.mp ind _ diff k)
  have c0 : w 3 * (c 0 : ℝ) = w 0 := rel 0
  have c2 : w 3 * (c 2 : ℝ) = w 2 := rel 2
  have unity : w 3 * ((c 0 : ℝ) + (c 2 : ℝ)) = 1 := by
    rw [mul_add, c0, c2, hw.even_sum]
  have nz : (c 0 : ℝ) + (c 2 : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at unity
    exact zero_ne_one unity
  have rat (k : Fin 4) : Scalar (c k : ℝ) := ⟨c k,rfl⟩
  have last : Scalar (w 3) := by
    rw [show w 3 = 1 / ((c 0 : ℝ) + (c 2 : ℝ)) from (eq_div_iff nz).mpr unity]
    exact Scalar.one.div ((rat 0).add (rat 2))
  intro k
  fin_cases k
  · exact c0 ▸ last.mul (rat 0)
  · have first : w 1 = 1 - w 3 := eq_sub_of_add_eq hw.odd_sum
    exact first.symm ▸ Scalar.one.sub last
  · exact c2 ▸ last.mul (rat 2)
  · exact last

theorem diagonal_point {q : Fin 5 → Point} (hq : AffineIndependent ℝ (Frame.framePart q))
    (rq : ∀ k, RationalPoint (q k)) {w : Fin 4 → ℝ} (hw : Frame.Balanced q w) :
    RationalPoint (w 0 • q 0 + w 2 • q 2) ∧
    w 0 • q 0 + w 2 • q 2 = w 1 • q 1 + w 3 • q 3 := by
  have h := diagonal_weights hq rq hw
  constructor
  · exact fun i => ((h 0).mul (rq 0 i)).add ((h 2).mul (rq 2 i))
  · funext i
    simpa only [Pi.add_apply, Pi.smul_apply, lift_coord] using congrFun hw.diagonal i.castSucc

theorem pyramid {p q : Fin 5 → Point} (hp : AffineIndependent ℝ (Frame.framePart p))
    (hq : AffineIndependent ℝ (Frame.framePart q)) (rp : ∀ k, RationalPoint (p k))
    (rq : ∀ k, RationalPoint (q k)) {w : Fin 4 → ℝ} (hw : Frame.Balanced q w)
    {a : ℝ} (ra : Scalar a) (ha : 0 < a) :
    let e := Frame.pyramidMap p q hp hq hw a ha
    RationalMap e.toLinearMap ∧ RationalMap e.symm.toLinearMap := by
  have rat := diagonal_weights hq rq hw
  have r : Coords (Frame.framePart (Frame.apexWeight w a)) := by
    intro k
    fin_cases k
    · exact rat 0
    · exact rat 1
    · exact rat 2
    · exact ra
  have pos : ∀ k, 0 < Frame.framePart (Frame.apexWeight w a) k := by
    intro k
    fin_cases k
    · exact hw.positive 0
    · exact hw.positive 1
    · exact hw.positive 2
    · exact ha
  exact tetrahedron hp hq (frame_points rp) (frame_points rq) r pos

#print axioms open_choice
#print axioms rational_dense
#print axioms simultaneous
#print axioms normalization
#print axioms positive_combination
#print axioms weighted
#print axioms matrix_iff
#print axioms transform
#print axioms projective
#print axioms reference
#print axioms compose
#print axioms rational_coordinates
#print axioms map_from_basis
#print axioms inverse
#print axioms rational_frame
#print axioms tetrahedron
#print axioms diagonal_weights
#print axioms diagonal_point
#print axioms pyramid

end
end PolyHex.Rational
