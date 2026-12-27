import CycleTheorem
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Actual singular chains in degrees one and two over the two-element field

The generators are continuous maps of the closed parameter domains
into the subtype of the solid. The codimension-one restrictions carry
the vertex orders AB, BC and AC. All signs agree in characteristic two.
-/
namespace PolyHex.Singular.F2
open Set Parity Finsupp
noncomputable section
variable {K : Set X}

abbrev UnitInterval := ↥(Icc (0 : ℝ) 1)
abbrev Arc (K : Set X) := ContinuousMap UnitInterval (↥K)
abbrev Triangle (K : Set X) := ContinuousMap (↥(stdSimplex ℝ (Fin 3))) (↥K)
abbrev OneChain (K : Set X) := Arc K →₀ ZMod 2
abbrev TwoChain (K : Set X) := Triangle K →₀ ZMod 2

theorem delta_eq : Δ = stdSimplex ℝ (Fin 3) := by
  ext x
  change (_ ∧ _ = 1) ↔ (_ ∧ ∑ i, x i = 1)
  rw [Fin.sum_univ_three,add_assoc]

private theorem line_cont (x y : X) : Continuous (line x y) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

def segmentMap {a b : X} (h : MapsTo (line a b) (Icc 0 1) K) : Arc K where
  toFun t := ⟨line a b t.val,h t.property⟩
  continuous_toFun := ((line_cont a b).comp continuous_subtype_val).subtype_mk _

def inclusion {a b : X} (ha : a ∈ Δ) (hb : b ∈ Δ) : Arc (stdSimplex ℝ (Fin 3)) :=
  segmentMap (a := a) (b := b) (fun _ ht => delta_eq.subset
    (Δ_convex ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)))

def boundary₂ : TwoChain K →ₗ[ZMod 2] OneChain K :=
  linearCombination (ZMod 2) fun σ : Triangle K =>
    single (σ.comp (inclusion A_mem B_mem)) 1 +
    single (σ.comp (inclusion B_mem C_mem)) 1 +
    single (σ.comp (inclusion A_mem C_mem)) 1

def restrict (s : Simplex K) : Triangle K where
  toFun x := ⟨s.map x.val,s.into (delta_eq.symm.subset x.property)⟩
  continuous_toFun := by
    have h : ContinuousOn s.map (stdSimplex ℝ (Fin 3)) := delta_eq ▸ s.cont
    exact (continuousOn_iff_continuous_restrict.mp h).subtype_mk _

open scoped Classical in
def extend (σ : Triangle K) (x : X) : X :=
  if h : x ∈ stdSimplex ℝ (Fin 3) then (σ ⟨x,h⟩).val else 0

theorem extend_eq (σ : Triangle K) {x : X} (h : x ∈ stdSimplex ℝ (Fin 3)) :
    extend σ x = (σ ⟨x,h⟩).val := by
  rw [extend,dif_pos h]

def toSimplex (σ : Triangle K) : Simplex K where
  map := extend σ
  cont := by
    rw [delta_eq,continuousOn_iff_continuous_restrict]
    have eq : (stdSimplex ℝ (Fin 3)).restrict (extend σ) = fun x => (σ x).val :=
      funext fun x => extend_eq σ x.property
    rw [eq]
    exact continuous_subtype_val.comp σ.continuous
  into := by
    intro x hx
    rw [extend_eq σ (delta_eq.subset hx)]
    exact (σ _).property

theorem restrict_extend (σ : Triangle K) : restrict (toSimplex σ) = σ := by
  apply ContinuousMap.ext
  intro x
  exact Subtype.ext (extend_eq σ x.property)

def ofList : List (Simplex K) → TwoChain K
  | [] => 0
  | s :: c => single (restrict s) 1 + ofList c

theorem represent (c : TwoChain K) : ∃ l, ofList l = c := by
  induction c using Finsupp.induction with
  | h0 => exact ⟨[],rfl⟩
  | ha σ b d _ nz ih =>
    obtain ⟨l,rfl⟩ := ih
    have hb : b = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ nz
    exact ⟨toSimplex σ :: l,by rw [ofList,restrict_extend,hb]⟩

#print axioms delta_eq
#print axioms segmentMap
#print axioms inclusion
#print axioms boundary₂
#print axioms restrict
#print axioms toSimplex
#print axioms restrict_extend
#print axioms ofList
#print axioms represent
end
end PolyHex.Singular.F2
