import BoundaryFiniteMesh
import HomologyTheorem

/-!
# Each individual unnumbered cycle represents a singular homology class

The edges of a cycle can be read in any chosen listing of the quads and
the global sides. For this same set of edges, bounding a chain is
equivalent to vanishing of the singular homology class.
-/
namespace PolyHex.Prescribed.Unnumbered
open Cubical
variable {K : Set X} {B : Finset Tuple} {F q : ℕ} {Q : Grid K F q}

theorem Lists.homology (h : Lists Q B) (hc : IsClosed K) :
    Cycles K B ↔ HomologyConditions Q hc :=
  h.cycles.trans (Q.conditions_iff_unordered.symm.trans (homology_iff Q hc).symm)

theorem Lists.cycle_class (h : Lists Q B) (hc : IsClosed K)
    {E : Finset (Set X)} (edges : ∀ e ∈ E, Edge B e) (cycle : Unordered.EvenDegrees E) :
    ∃ v, ∃ hv : Q.IsCycle (selectedEdges v),
      (selectedEdges v).map Q.edgePair = E ∧
      (Unordered.Bounds K E ↔ Q.cycleClass hc v hv = 0) := by
  have sub : E ⊆ Q.unorderedEdges := fun e he => (h.edges e).mp (edges e he)
  obtain ⟨s,rfl⟩ := (Q.pair_subsets E).mp sub
  let v := fun j => decide (j ∈ s)
  have same : selectedEdges v = s := selectedEdges_mask s
  have hv : Q.IsCycle (selectedEdges v) := same.symm ▸ (Q.evenDegrees_pairs s).mp cycle
  refine ⟨v,hv,congrArg (fun z => Finset.map Q.edgePair z) same,?_⟩
  rw [← Q.nullBoundary_iff_vanish,← Q.boundsChain_iff,same,Q.bounds_pairs]

#print axioms Lists.homology
#print axioms Lists.cycle_class
end PolyHex.Prescribed.Unnumbered
