import SingularHomology

/-!
# Exact identification with ordinary degree-one singular homology

The parity of the number of selected edges incident to a physical
point is its coefficient in the boundary of the induced one-chain.
Thus a graph cycle defines a homology class. Its vanishing is exactly
the predicate used in Theorem One.
-/
namespace PolyHex.Prescribed.Grid
open Cubical Parity Singular.F2
noncomputable section
variable {K : Set X} {F q : ℕ} (Q : Grid K F q) (hc : IsClosed K)

theorem degree_iff (v : Fin q → Bool) (x : X) :
    Q.degree (selectedEdges v) x % 2 = 0 ↔
      atPoints (pointMark x) (boundary₁ (Q.edgeChain hc v)) = 0 := by
  classical
  let w := fun j => addBit (pointMark x (Q.edges j).1) (pointMark x (Q.edges j).2)
  have eval : atPoints (pointMark x) (boundary₁ (Q.edgeChain hc v)) = bit (dot v w) := by
    rw [at_boundary,edgeChain,test_edges _ (ends_directed _)]
    simp only [w,Singular.F2.ends,Singular.line,sub_zero,sub_self,zero_smul,one_smul,add_zero,zero_add]
  have same :
      (selectedEdges v).filter (fun j => (Q.edges j).1 = x ∨ (Q.edges j).2 = x) =
        selectedEdges (fun j => v j && w j) := by
    ext j
    obtain ⟨_,ne,_⟩ := Q.side j
    by_cases first : (Q.edges j).1 = x
    · have last : (Q.edges j).2 ≠ x := fun e => ne (first.trans e.symm)
      simp [mem_selectedEdges,w,pointMark,first,last,addBit]
    · simp [mem_selectedEdges,w,pointMark,first,addBit]
  have bit_zero (b : Bool) : bit b = 0 ↔ b = false := by cases b <;> decide
  rw [degree,same,eval,bit_zero,dot_as_parity,parity_false_iff]

theorem isCycle_iff_kernel (v : Fin q → Bool) :
    Q.IsCycle (selectedEdges v) ↔ boundary₁ (Q.edgeChain hc v) = 0 := by
  constructor
  · intro h
    apply Finsupp.ext
    intro x
    exact (at_point _ x).symm.trans ((Q.degree_iff hc v x.val).mp (h _))
  · intro h x
    apply (Q.degree_iff hc v x).mpr
    rw [h,map_zero]

def cycleClass (v : Fin q → Bool) (h : Q.IsCycle (selectedEdges v)) : H₁ K :=
  homologyClass (Q.edgeChain hc v) ((Q.isCycle_iff_kernel hc v).mp h)

theorem nullBoundary_iff_vanish (v : Fin q → Bool) (h : Q.IsCycle (selectedEdges v)) :
    NullBoundary Q v ↔ Q.cycleClass hc v h = 0 :=
  (Q.nullBoundary_iff_range hc v).trans (homologyClass_zero _ _).symm

theorem conditions_iff_homology :
    Conditions Q ↔ F % 2 = 0 ∧
      ∀ v, ∀ h : Q.IsCycle (selectedEdges v), Q.cycleClass hc v h = 0 →
        (selectedEdges v).card % 2 = 0 := by
  rw [Q.conditions_iff_cycles]
  refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun h => ?_
  rw [Q.nullBoundary_iff_vanish hc v h]

#print axioms degree_iff
#print axioms isCycle_iff_kernel
#print axioms cycleClass
#print axioms nullBoundary_iff_vanish
#print axioms conditions_iff_homology
end
end PolyHex.Prescribed.Grid
