import SingularBoundary
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# First singular homology of the solid over ZMod 2

Zero-chains are supported on points of the solid. The linear map on
one-chains adds the two endpoints of each directed arc. Its kernel
contains the image of the triangle boundary map.
-/
namespace PolyHex.Singular.F2
open Set Parity Finsupp
noncomputable section
variable {K : Set X}

abbrev ZeroChain (K : Set X) := (↥K) →₀ ZMod 2

def start : UnitInterval := ⟨0,left_mem_Icc.mpr zero_le_one⟩
def finish : UnitInterval := ⟨1,right_mem_Icc.mpr zero_le_one⟩

def boundary₁ : OneChain K →ₗ[ZMod 2] ZeroChain K :=
  linearCombination (ZMod 2) fun p : Arc K => single (p start) 1 + single (p finish) 1

def ends (f : X → Bool) (p : Path) : Bool := addBit (f (p 0)) (f (p 1))

theorem ends_directed (f : X → Bool) : DirectedTest (ends f) := by
  constructor
  intro p q e
  unfold ends
  rw [e (left_mem_Icc.mpr zero_le_one),e (right_mem_Icc.mpr zero_le_one)]

def atPoints (f : X → Bool) : ZeroChain K →ₗ[ZMod 2] ZMod 2 :=
  linearCombination (ZMod 2) fun p => bit (f p.val)

theorem at_boundary (f : X → Bool) (z : OneChain K) :
    atPoints f (boundary₁ z) = test (ends f) z := by
  induction z using Finsupp.induction with
  | h0 => simp
  | ha p b z _ _ ih =>
    rw [map_add,map_add,map_add,ih]
    apply congrArg (· + _)
    rw [boundary₁,linearCombination_single,map_smul,map_add,atPoints,linearCombination_single,
      linearCombination_single,one_smul,one_smul,test,linearCombination_single,ends,
      asPath_eq _ (left_mem_Icc.mpr zero_le_one),asPath_eq _ (right_mem_Icc.mpr zero_le_one),bit_add]
    rfl

open scoped Classical in
def pointMark (x y : X) := decide (y = x)

theorem at_point (c : ZeroChain K) (x : ↥K) :
    atPoints (pointMark x.val) c = c x := by
  classical
  let mark : X → Bool := fun y => decide (y = x.val)
  have eq (d : ZeroChain K) : atPoints mark d = d x := by
    induction d using Finsupp.induction with
    | h0 => simp
    | ha a b z _ _ ih =>
      rw [map_add,ih,add_apply]
      apply congrArg (· + z x)
      rw [atPoints,linearCombination_single,single_apply,bit]
      by_cases e : a = x <;> simp [mark,Subtype.val_inj,e]
  exact eq c

theorem atPoints_ext (c : ZeroChain K) :
    c = 0 ↔ ∀ f : X → Bool, atPoints f c = 0 := by
  classical
  constructor
  · rintro rfl f
    exact map_zero _
  intro h
  apply Finsupp.ext
  intro x
  exact (at_point c x).symm.trans (h _)

theorem cycle_iff (z : OneChain K) :
    boundary₁ z = 0 ↔ ∀ f : X → Bool, test (ends f) z = 0 := by
  rw [atPoints_ext]
  simp only [at_boundary]

theorem square_zero (z : TwoChain K) : boundary₁ (boundary₂ z) = 0 := by
  obtain ⟨l,rfl⟩ := represent z
  rw [cycle_iff]
  intro f
  rw [test_boundary _ (ends_directed f)]
  have rim_zero (s : Simplex K) : directedRim (ends f) s = false := by
    simp only [directedRim,ends,side,line,sub_zero,sub_self,zero_smul,one_smul,add_zero,zero_add]
    exact (by decide : ∀ a b c : Bool,
      addBit (addBit (addBit a b) (addBit b c)) (addBit a c) = false) _ _ _
  have vanish : Parity.total l (directedRim (ends f)) = false := by
    induction l with
    | nil => rfl
    | cons s _ ih => rw [Parity.total,rim_zero,ih]; rfl
  rw [vanish]
  rfl

def cycles (K : Set X) : Submodule (ZMod 2) (OneChain K) := LinearMap.ker boundary₁

theorem boundaries_le_cycles :
    LinearMap.range (boundary₂ (K := K)) ≤ cycles K := by
  rintro _ ⟨z,rfl⟩
  exact square_zero z

def boundaries (K : Set X) : Submodule (ZMod 2) (cycles K) :=
  (LinearMap.range boundary₂).comap (cycles K).subtype

abbrev H₁ (K : Set X) := (cycles K) ⧸ boundaries K

def homologyClass (z : OneChain K) (h : boundary₁ z = 0) : H₁ K :=
  Submodule.Quotient.mk (⟨z,h⟩ : cycles K)

theorem homologyClass_zero (z : OneChain K) (h : boundary₁ z = 0) :
    homologyClass z h = 0 ↔ z ∈ LinearMap.range boundary₂ :=
  Submodule.Quotient.mk_eq_zero (boundaries K)

#print axioms boundary₁
#print axioms ends_directed
#print axioms at_boundary
#print axioms at_point
#print axioms atPoints_ext
#print axioms cycle_iff
#print axioms square_zero
#print axioms boundaries_le_cycles
#print axioms H₁
#print axioms homologyClass
#print axioms homologyClass_zero
end
end PolyHex.Singular.F2
