import BoundaryJoint
import FlagContact
import CubicalAssembly

/-!
# A coherent choice of vertices for pulling

Only mutual membership of the chosen vertices in two sets of extreme
points requires the two choices to agree. A single global well-order
supplies this rule without restrictions on the input geometry.
-/
namespace PolyHex.Prescribed.Pulling
open Set Cubical

structure Rule where
  pick : Set X → X
  mem : ∀ {S : Set X}, (S.extremePoints ℝ).Nonempty → pick S ∈ S.extremePoints ℝ
  same : ∀ {S T : Set X}, pick S ∈ T.extremePoints ℝ → pick T ∈ S.extremePoints ℝ →
    pick S = pick T

theorem exists_rule : Nonempty Rule := by
  classical
  have wf : WellFounded (WellOrderingRel (α := X)) := WellOrderingRel.isWellOrder.wf
  let p := fun S : Set X => if h : (S.extremePoints ℝ).Nonempty then
    wf.min (S.extremePoints ℝ) h else 0
  have least (S : Set X) (x) (hx : x ∈ S.extremePoints ℝ) :
      ¬ WellOrderingRel x (p S) := by
    have ne : (S.extremePoints ℝ).Nonempty := ⟨x,hx⟩
    simp only [p,dif_pos ne]
    exact wf.not_lt_min _ ne hx
  refine ⟨⟨p,?_,?_⟩⟩
  · intro S h
    simp only [p,dif_pos h]
    exact wf.min_mem _ h
  · intro S T h g
    exact ((trichotomous_of WellOrderingRel (p S) (p T)).resolve_left
      (least T _ h)).resolve_right (least S _ g)

/-- The generators of a simplex obtained by successive choices in faces
that omit the preceding vertex. The empty simplex ends the recursion. -/
inductive Pull (o : Rule) : Set X → Set X → Prop where
  | empty (S : Set X) : Pull o S ∅
  | step {S T V : Set X} (cv : Convex ℝ S) (hz : o.pick S ∈ S.extremePoints ℝ)
      (ext : IsExtreme ℝ S T) (miss : o.pick S ∉ T) (tail : Pull o T V) :
      Pull o S (insert (o.pick S) V)

theorem pull_point (o : Rule) (x : X) : Pull o {x} {x} := by
  have hz : o.pick {x} ∈ ({x} : Set X).extremePoints ℝ := o.mem (by simp)
  have he : o.pick {x} = x := by simpa using hz
  have ex : IsExtreme ℝ ({x} : Set X) ∅ := by
    refine ⟨empty_subset _, ?_⟩
    intro _ _ _ _ _ h
    exact False.elim h
  have p := Pull.step (convex_singleton x) hz ex (by simp) (Pull.empty (o := o) _)
  simpa [he] using p

private theorem edge_start (o : Rule) {x y : X} (h : x ≠ y)
    (hp : o.pick (segment ℝ x y) = x) :
    Pull o (segment ℝ x y) {x,y} := by
  have hy : y ∈ (segment ℝ x y).extremePoints ℝ := by
    rw [segment_symm]
    exact segment_endpoint _ _
  have hz := o.mem ⟨x,segment_endpoint x y⟩
  have miss : o.pick (segment ℝ x y) ∉ ({y} : Set X) := by simpa [hp] using h
  have p := Pull.step (convex_segment x y) hz (isExtreme_singleton.mpr hy) miss
    (pull_point o y)
  rwa [hp] at p

theorem pull_edge (o : Rule) (x y : X) : Pull o (segment ℝ x y) {x,y} := by
  by_cases h : x = y
  · subst y
    simpa using pull_point o x
  have hz := o.mem ⟨x,segment_endpoint x y⟩
  have sub : o.pick (segment ℝ x y) ∈ ({x,y} : Set X) := by
    rw [← convexHull_pair] at hz ⊢
    exact extremePoints_convexHull_subset hz
  rcases mem_insert_iff.mp sub with e|e
  · exact edge_start o h e
  · rw [segment_symm,Set.pair_comm]
    exact edge_start o (Ne.symm h) (by rw [segment_symm]; exact e)

#print axioms exists_rule
#print axioms pull_edge
end PolyHex.Prescribed.Pulling
