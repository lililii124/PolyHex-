import ReferenceProof
import TileKeep
import TileRings
import TraceStage
import TileT0Gaps
import TileT1Gaps
import TileP0Gaps
import TileP1Gaps

/-!
# Preservation of every intact parent face, including points and edges

The missing samples lie at the centroids of the two selected triangles
of a tetrahedron, or at the centroid of the selected side and the base
center of a pyramid. This verifies the exclusions used by the vertex
case analysis without any global assumption on the shape of a route.
-/
namespace PolyHex
open Set Cubical Prescribed
namespace TileCert

namespace T0
theorem preserve : filling.Preserve (Tet TetPassage.v) := by
  have inside : support rest k ⊆ hull parent k := by
    rw [← full_hull,support_append]
    exact subset_union_left
  have h : filling.Preserve (hull parent k) := by
    refine keep_tet (a := p0) (b := p1) (c := p2) (d := p3) (u := p5)
      skin_exact ?_ ?_ ?_ ?_ ?_ ?_
    · rw [remainder_eq]
      exact inside
    · rw [remainder_eq]
      exact gap1 away1
    · rw [remainder_eq]
      exact gap2 away2
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
  exact (congrArg filling.Preserve parent_eq).mp h

#print axioms preserve
end T0

namespace T1
theorem preserve : filling.Preserve (Tet TetPassage.v) := by
  have inside : support rest k ⊆ hull parent k := by
    rw [← full_hull,support_append]
    exact subset_union_left
  have h : filling.Preserve (hull parent k) := by
    refine keep_tet (a := p0) (b := p1) (c := p2) (d := p3) (u := p6)
      skin_exact ?_ ?_ ?_ ?_ ?_ ?_
    · rw [remainder_eq]
      exact inside
    · rw [remainder_eq]
      exact gap1 away1
    · rw [remainder_eq]
      exact gap2 away2
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
  exact (congrArg filling.Preserve parent_eq).mp h

#print axioms preserve
end T1

namespace P0
theorem preserve : filling.Preserve (Turns.roof) := by
  have inside : support rest k ⊆ hull parent k := by
    rw [← full_hull,support_append]
    exact subset_union_left
  have h : filling.Preserve (hull parent k) := by
    refine keep_pyramid (a := p0) (b := p1) (c := p2) (d := p3) (z := p4) (u := p18)
      skin_exact ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [remainder_eq]
      exact inside
    · rw [remainder_eq]
      exact gap1 away1
    · rw [remainder_eq]
      exact gap2 away2
    · rw [remainder_eq]
      exact gap3 away2
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
  exact (congrArg filling.Preserve parent_eq).mp h

#print axioms preserve
end P0

namespace P1
theorem preserve : filling.Preserve (Turns.roof) := by
  have inside : support rest k ⊆ hull parent k := by
    rw [← full_hull,support_append]
    exact subset_union_left
  have h : filling.Preserve (hull parent k) := by
    refine keep_pyramid (a := p0) (b := p1) (c := p2) (d := p3) (z := p4) (u := p17)
      skin_exact ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [remainder_eq]
      exact inside
    · rw [remainder_eq]
      exact gap1 away1
    · rw [remainder_eq]
      exact gap2 away2
    · rw [remainder_eq]
      exact gap3 away2
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_self _ _))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _))))
    · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self _ _)))))
  exact (congrArg filling.Preserve parent_eq).mp h

#print axioms preserve
end P1

end TileCert

open TileCert in
theorem reference_traces : ReferenceTraces := by
  constructor
  · rintro (_|_)
    · exact ⟨T0.filling,_,T0.skin_exact,range_subset_iff.mpr T0.entry_ring,
        range_subset_iff.mpr T0.exit_ring,T0.preserve⟩
    · exact ⟨T1.filling,_,T1.skin_exact,range_subset_iff.mpr T1.entry_ring,
        range_subset_iff.mpr T1.exit_ring,T1.preserve⟩
  · rintro (_|_)
    · exact ⟨P0.filling,_,P0.skin_exact,range_subset_iff.mpr P0.exit_ring,P0.preserve⟩
    · exact ⟨P1.filling,_,P1.skin_exact,range_subset_iff.mpr P1.exit_ring,P1.preserve⟩

#print axioms reference_traces
end PolyHex
