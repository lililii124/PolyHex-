import HalfFacets
import ConeGrid
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Encoding a prescribed triangle by four planes

The vertices span a plane. A fourth point is chosen rationally off that
plane. The four affine barycentric coordinates of this frame give the
supporting equation and three side inequalities. The side constraints
record seams even on a planar patch containing several grid faces.
-/
namespace PolyHex.TrianglePlanes
open Set Prescribed Cubical Rational RealWeights
noncomputable section

theorem fourth (t : Fin 3 → X) (hi : AffineIndependent ℝ t) :
    ∃ z : X, RationalPoint z ∧ AffineIndependent ℝ (Fin.cons z t : Fin 4 → X) := by
  let A := affineSpan ℝ (range t)
  have h : (↑A : Set X) ≠ univ := by
    intro eq
    have top : A = ⊤ := AffineSubspace.coe_injective eq
    have dim := hi.finrank_vectorSpan (n:=2) (by decide)
    rw [← direction_affineSpan, show affineSpan ℝ (range t) = ⊤ from top,
      AffineSubspace.direction_top] at dim
    simp [X] at dim
  obtain ⟨z,hz,hq⟩ := open_choice A.closed_of_finiteDimensional.isOpen_compl
    (nonempty_compl.mpr h)
  exact ⟨z,hq,ConeSimplex.independent_cons_of_not_mem hi hz⟩

def zeroLift : X →ₗ[ℝ] HPoint where
  toFun x := lift x - lift 0
  map_add' x y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (lift (x+y) - lift 0) 3 = (lift x - lift 0 + (lift y - lift 0)) 3
      simp [lift_last]
    · simp [lift_coord]
  map_smul' r x := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change (lift (r • x) - lift 0) 3 = (r • (lift x - lift 0)) 3
      simp [lift_last]
    · simp [lift_coord]

variable {v : Fin 4 → X} (h : AffineIndependent ℝ v)
def bary (x : X) := (Frame.homogeneousBasis v h).equivFun (lift x)
def L (i : Fin 4) : X →ₗ[ℝ] ℝ := ((Frame.homogeneousBasis v h).coord i).comp zeroLift
def d (i : Fin 4) : ℝ := -bary h 0 i

theorem equation (x : X) (i : Fin 4) : L h i x - d h i = bary h x i := by
  let f := (Frame.homogeneousBasis v h).coord i
  change f (lift x - lift 0) - -f (lift 0) = f (lift x)
  rw [map_sub,sub_neg_eq_add,sub_add_cancel]

theorem bary_vertex (i j : Fin 4) : bary h (v i) j = if i = j then 1 else 0 := by
  unfold bary
  rw [← Frame.homogeneousBasis_apply v h i,Basis.equivFun_self]

theorem nonzero (i : Fin 4) : L h i ≠ 0 := by
  intro e
  have a := equation h (v i) i
  have b := equation h (v (i+1)) i
  rw [bary_vertex,if_pos rfl,e,LinearMap.zero_apply] at a
  rw [bary_vertex,if_neg ((by decide : ∀ k : Fin 4, k+1 ≠ k) i),e,LinearMap.zero_apply] at b
  exact one_ne_zero (a.symm.trans b)

theorem synthesis (x : X) : ∑ i, bary h x i • lift (v i) = lift x := by
  simpa only [Frame.homogeneousBasis_apply,bary] using
    (Frame.homogeneousBasis v h).sum_equivFun (lift x)

theorem mass (x : X) : ∑ i, bary h x i = 1 := by
  simpa only [Finset.sum_apply,Pi.smul_apply,lift_last,smul_eq_mul,mul_one] using
    congrFun (synthesis h x) 3

theorem evaluation (x : X) : StellarMap.evaluate v (bary h x) = x := by
  funext j
  simpa only [StellarMap.evaluate_apply,Finset.sum_apply,Pi.smul_apply,lift_coord] using
    congrFun (synthesis h x) j.castSucc

theorem bary_rat (r : ∀ i, RationalPoint (v i)) {x : X} (rx : RationalPoint x) :
    Coords (bary h x) := by
  obtain ⟨w,hw⟩ := rational_coordinates (Frame.lift_independent h)
    (fun i => lift_rat (r i)) (lift_rat rx)
  have eq : bary h x = fun i => (w i : ℝ) := by
    apply (Frame.homogeneousBasis v h).equivFun.symm.injective
    rw [Basis.equivFun_symm_apply,Basis.equivFun_symm_apply]
    simp only [Frame.homogeneousBasis_apply]
    exact (synthesis h x).trans hw.symm
  exact fun i => ⟨w i,(congrFun eq i).symm⟩

theorem plane_rat (r : ∀ i, RationalPoint (v i)) (i : Fin 4) :
    Scalar (d h i) ∧ ∀ x, RationalPoint x → Scalar (L h i x) := by
  have base := bary_rat h r (x:=0) (fun _ => Scalar.zero) i
  constructor
  · exact (show (0:ℝ) - bary h 0 i = d h i from zero_sub _).symm ▸ Scalar.zero.sub base
  · intro x rx
    have eq := equation h x i
    rw [d,sub_neg_eq_add] at eq
    rw [eq_sub_iff_add_eq.mpr eq]
    exact (bary_rat h r rx i).sub base

theorem face_test (x : X) (U : Set (Fin 4)) :
    x ∈ convexHull ℝ (v '' U) ↔
    (∀ i, d h i ≤ L h i x) ∧ ∀ i ∉ U, L h i x = d h i := by
  have eq : x ∈ convexHull ℝ (v '' U) ↔ bary h x ∈ Stellar.face U := by
    rw [← StellarMap.eval_face]
    constructor
    · rintro ⟨w,hw,rfl⟩
      have same := StellarMap.eval_unique h ((mass h _).trans hw.1.2.symm) (evaluation h _)
      rw [same]
      exact hw
    · exact fun u => ⟨_,u,evaluation h x⟩
  rw [eq]
  constructor
  · rintro ⟨⟨nn,_⟩,zero⟩
    exact ⟨fun i => sub_nonneg.mp ((equation h x i).symm ▸ nn i),
      fun i hi => sub_eq_zero.mp ((equation h x i).trans (zero i hi))⟩
  · rintro ⟨nn,zero⟩
    exact ⟨⟨fun i => by rw [← equation]; exact sub_nonneg.mpr (nn i),mass h _⟩,
      fun i hi => by rw [← equation,zero i hi,sub_self]⟩

theorem base_test {z : X} {t : Fin 3 → X}
    (hi : AffineIndependent ℝ (Fin.cons z t : Fin 4 → X)) (x : X) :
    x ∈ Tri t ↔ (∀ i, d hi i ≤ L hi i x) ∧ L hi 0 x = d hi 0 := by
  let U := {i : Fin 4 | i ≠ 0}
  let V := (Fin.cons z t : Fin 4 → X)
  have image : V '' U = range t := by
    ext y
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      exact ⟨j,by simp [V]⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j.succ,Fin.succ_ne_zero j,by simp [V]⟩
  unfold Tri
  rw [← image,face_test hi]
  simp [U]

#print axioms fourth
#print axioms equation
#print axioms nonzero
#print axioms synthesis
#print axioms mass
#print axioms evaluation
#print axioms bary_rat
#print axioms plane_rat
#print axioms face_test
#print axioms base_test

end
end PolyHex.TrianglePlanes
