import MirrorBandRim
import QuadNetJoin

/-!
# Two subedges on each of the four rim edges

Split points lie in open segments. A split point belonging to a
second edge would force that second edge to contain the whole original
edge, so the eight subedges have distinct geometric supports.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed Reflection
noncomputable section

def rimPair (m : Fin 4 → Plane) (k : Tile) : Plane × Plane :=
  if k.2 then (m k.1,base (even k.1)) else (base (odd k.1),m k.1)

def RimMarks (m : Fin 4 → Plane) : Prop :=
  ∀ i, m i ∈ openSegment ℝ (base (odd i)) (base (even i))

variable {m : Fin 4 → Plane} (mark : RimMarks m)

theorem pair_point (m : Fin 4 → Plane) (k : Tile) : m k.1 ∈ strand (rimPair m k) := by
  obtain ⟨i,b⟩ := k
  cases b
  · exact right_mem_segment _ _ _
  · exact left_mem_segment _ _ _

include mark in
theorem pair_union (i : Fin 4) :
    strand (rimPair m (i,false)) ∪ strand (rimPair m (i,true)) = edge i := by
  have m' := openSegment_subset_segment ℝ _ _ (flat_in_open (mark i))
  ext x
  change x ∈ segment ℝ (base (odd i)) (m i) ∪ segment ℝ (m i) (base (even i)) ↔
    x ∈ segment ℝ (base (odd i)) (base (even i))
  rw [mem_union,← flat_in_segment,← flat_in_segment,← flat_in_segment,QuadNet.Edge.split m']
  exact Iff.rfl

include mark in
theorem pair_sub (k : Tile) : strand (rimPair m k) ⊆ edge k.1 := by
  rw [← pair_union mark]
  obtain ⟨i,b⟩ := k
  cases b
  · exact subset_union_left
  · exact subset_union_right

namespace Model
variable (D : Model)

include mark in
theorem rim_cover : (⋃ j, strand (rimPair m j)) = rim D.supports := by
  rw [← D.rim_edges]
  refine Subset.antisymm (iUnion_subset
    (fun k => (pair_sub mark k).trans (subset_iUnion edge k.1))) (iUnion_subset (fun i => ?_))
  rw [← pair_union mark]
  exact union_subset (subset_iUnion (fun j => strand (rimPair m j)) (i,false))
    (subset_iUnion (fun j => strand (rimPair m j)) (i,true))

include D in
theorem base_ne (i : Fin 4) : base (odd i) ≠ base (even i) := by
  intro e
  have eq : D.point (false,odd i) = D.point (false,even i) := by
    change flat (base (odd i),0) = flat (base (even i),0)
    rw [e]
  exact (by decide : ∀ i, odd i ≠ even i) i (congrArg Prod.snd (D.point_inj eq))

include D mark in
theorem strict_mark (i : Fin 4) : Sbtw ℝ (base (odd i)) (m i) (base (even i)) := by
  apply sbtw_iff_mem_image_Ioo_and_ne.mpr
  rw [← openSegment_eq_image_lineMap]
  exact ⟨mark i,D.base_ne i⟩

include D mark in
theorem rim_ne (k : Tile) : (rimPair m k).1 ≠ (rimPair m k).2 := by
  obtain ⟨i,b⟩ := k
  cases b
  · exact (D.strict_mark mark i).ne_left.symm
  · exact (D.strict_mark mark i).ne_right

include D mark in
private theorem halves_ne (i : Fin 4) :
    strand (rimPair m (i,false)) ≠ strand (rimPair m (i,true)) := by
  intro e
  have left : base (odd i) ∈ segment ℝ (m i) (base (even i)) :=
    e.subset (left_mem_segment _ _ _)
  have p := (D.middle_extreme i).1 (openSegment_subset_segment ℝ _ _ (flat_in_open (mark i)))
  have ex := D.point_extreme (false,odd i)
  have eq := (mem_extremePoints_iff_forall_segment.mp ex).2 _ p _
    (D.point_extreme (false,even i)).1 (flat_in_segment.mpr left)
  have eq' : flat (m i,0) = flat (base (odd i),0) ∨
    flat (base (even i),0) = flat (base (odd i),0) := eq
  rcases eq' with bad|bad
  · exact (D.strict_mark mark i).ne_left (congrArg Prod.fst (flat.injective bad))
  · exact (D.base_ne i).symm (congrArg Prod.fst (flat.injective bad))

include D mark in
theorem rim_injective : Function.Injective (fun j => strand (rimPair m j)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ eq
  have hit : m i ∈ edge j := pair_sub mark (j,c) (eq.subset (pair_point m (i,b)))
  have same := D.edge_private (mark i) hit
  subst j
  cases b <;> cases c
  · rfl
  · exact (D.halves_ne mark i eq).elim
  · exact (D.halves_ne mark i eq.symm).elim
  · rfl

#print axioms rim_cover
#print axioms base_ne
#print axioms strict_mark
#print axioms rim_ne
#print axioms rim_injective
end Model
#print axioms pair_point
#print axioms pair_union
#print axioms pair_sub
end
end PolyHex.MirrorBand
