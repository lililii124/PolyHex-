import SingularChains

/-!
# Directed path tests detect exact coefficients of singular chains

Evaluation at the three ordered face restrictions agrees with the
list calculation for any directed path test.
-/
namespace PolyHex.Singular.F2
open Set Parity Finsupp
noncomputable section
variable {K : Set X}

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

theorem bit_injective : Function.Injective bit := by
  intro a b
  exact (by decide : ∀ x y, bit x = bit y → x = y) a b

theorem bit_add (a b : Bool) : bit (addBit a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

def asPath (p : Arc K) : Path := fun t => if h : t ∈ Icc (0 : ℝ) 1 then (p ⟨t,h⟩).val else 0

theorem asPath_eq (p : Arc K) {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    asPath p t = (p ⟨t,h⟩).val := by
  rw [asPath,dif_pos h]

theorem asPath_iff (p q : Arc K) : EqOn (asPath p) (asPath q) (Icc 0 1) ↔ p = q := by
  constructor
  · intro h
    apply ContinuousMap.ext
    intro t
    exact Subtype.ext ((asPath_eq p t.property).symm.trans
      ((h t.property).trans (asPath_eq q t.property)))
  · rintro rfl
    exact fun _ _ => rfl

def test (w : Path → Bool) : OneChain K →ₗ[ZMod 2] ZMod 2 :=
  linearCombination (ZMod 2) fun p => bit (w (asPath p))

theorem test_single (w : Path → Bool) (p : Arc K) :
    test w (single p 1) = bit (w (asPath p)) := by
  rw [test,linearCombination_single,one_smul]

theorem test_indicator (p : Arc K) (z : OneChain K) :
    test (pathIndicator (asPath p)) z = z p := by
  classical
  induction z using Finsupp.induction with
  | h0 => simp
  | ha q b z _ _ ih =>
    rw [map_add,ih,Finsupp.add_apply]
    apply congrArg (· + z p)
    rw [test,linearCombination_single,Finsupp.single_apply,bit]
    by_cases eq : q = p <;> simp [pathIndicator_true,asPath_iff,eq]

theorem test_ext {z y : OneChain K} :
    z = y ↔ ∀ w : Path → Bool, DirectedTest w → test w z = test w y := by
  constructor
  · rintro rfl
    exact fun _ _ => rfl
  · intro h
    exact Finsupp.ext fun p => (test_indicator p z).symm.trans
      ((h _ (pathIndicator_test _)).trans (test_indicator p y))

theorem test_boundary (w : Path → Bool) (hw : DirectedTest w) (l : List (Simplex K)) :
    test w (boundary₂ (ofList l)) = bit (total l (directedRim w)) := by
  have face (s : Simplex K) {a b : X} (ha : a ∈ Δ) (hb : b ∈ Δ) :
      w (asPath ((restrict s).comp (inclusion ha hb))) = w (side s.map a b) :=
    hw.congr fun _ h => asPath_eq _ h
  induction l with
  | nil =>
    rw [ofList,map_zero,map_zero]
    rfl
  | cons s l ih =>
    rw [ofList,map_add,map_add,ih,Parity.total,bit_add]
    apply congrArg (· + _)
    rw [boundary₂,linearCombination_single,one_smul,map_add,map_add,test_single,test_single,
      test_single,face,face,face,directedRim,bit_add,bit_add]

#print axioms bit_injective
#print axioms bit_add
#print axioms asPath_iff
#print axioms test
#print axioms test_indicator
#print axioms test_ext
#print axioms test_boundary
end
end PolyHex.Singular.F2
