import SingularEvaluation

/-!
# Null boundary is membership in the image of the singular boundary

The selected one-chain uses the straight parametrization of each
edge with its chosen ordering. Its coefficients are elements of
ZMod 2. No cellular or simplicial comparison hypothesis is used.
-/
namespace PolyHex.Singular.F2
open Set Parity Finsupp
noncomputable section
variable {K : Set X}

variable {q : ℕ}

theorem bit_dot (v w : Fin q → Bool) :
    bit (dot v w) = ∑ j, bit (v j) * bit (w j) := by
  have mul (a b) : bit (a && b) = bit a * bit b := by
    cases a <;> cases b <;> decide
  induction q with
  | zero =>
    simp [dot,bit]
  | succ n ih =>
    rw [dot,bit_add,mul,ih,Fin.sum_univ_succ]
    rfl

def edges (e : Fin q → X × X)
    (inK : ∀ j, MapsTo (line (e j).1 (e j).2) (Icc 0 1) K) (v : Fin q → Bool) :
    OneChain K := ∑ j, single (segmentMap (inK j)) (bit (v j))

theorem test_edges (w : Path → Bool) (hw : DirectedTest w)
    (e : Fin q → X × X) (inK : ∀ j, MapsTo (line (e j).1 (e j).2) (Icc 0 1) K)
    (v : Fin q → Bool) :
    test w (edges e inK v) = bit (dot v fun j => w (line (e j).1 (e j).2)) := by
  rw [edges,map_sum,bit_dot]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [test,linearCombination_single,smul_eq_mul]
  exact congrArg (fun b => bit (v j) * bit b) (hw.congr fun _ h => asPath_eq _ h)

theorem directed_iff_image (e : Fin q → X × X)
    (inK : ∀ j, MapsTo (line (e j).1 (e j).2) (Icc 0 1) K) (v : Fin q → Bool) :
    DirectedBounds K e v ↔ edges e inK v ∈ LinearMap.range boundary₂ := by
  constructor
  · rintro ⟨l,h⟩
    refine ⟨ofList l,test_ext.mpr ?_⟩
    intro w hw
    rw [test_boundary w hw,test_edges w hw,h w hw]
  · rintro ⟨z,h⟩
    obtain ⟨l,rfl⟩ := represent z
    refine ⟨l,?_⟩
    intro w hw
    apply bit_injective
    rw [← test_boundary w hw,h,test_edges w hw]

#print axioms bit_dot
#print axioms edges
#print axioms test_edges
#print axioms directed_iff_image
end
end PolyHex.Singular.F2

namespace PolyHex.Prescribed.Grid
open Cubical Singular.F2
variable {K : Set X} {F q : ℕ} (Q : Grid K F q)

noncomputable def edgeChain (hc : IsClosed K) (v : Fin q → Bool) : OneChain K :=
  Singular.F2.edges Q.edges (Q.segments hc) v

theorem nullBoundary_iff_range (hc : IsClosed K) (v : Fin q → Bool) :
    NullBoundary Q v ↔ Q.edgeChain hc v ∈ LinearMap.range boundary₂ :=
  (Singular.directed_iff_counts K Q.edges v).symm.trans
    (directed_iff_image Q.edges (Q.segments hc) v)

theorem conditions_iff_singular (hc : IsClosed K) :
    Conditions Q ↔ F % 2 = 0 ∧ ∀ v, Q.IsCycle (selectedEdges v) →
      Q.edgeChain hc v ∈ LinearMap.range boundary₂ → (selectedEdges v).card % 2 = 0 := by
  simp only [Q.conditions_iff_cycles,Q.nullBoundary_iff_range hc]

#print axioms edgeChain
#print axioms nullBoundary_iff_range
#print axioms conditions_iff_singular
end PolyHex.Prescribed.Grid
