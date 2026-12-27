import PullBase

/-!
# Pulling the two halves of a quadrilateral

The diagonal through the chosen vertex makes each triangle the cone
over an original side that misses that vertex.
-/
namespace PolyHex.Prescribed.Pulling
open Set Cubical

private def halfIndex (d b : Bool) : Fin 3 → Fin 4 :=
  let a : Fin 4 := if d then 1 else 0
  ![a, if b then a+3 else a+1, a+2]

private theorem opposite_sides : ∀ i : Fin 4, ∃ d : Bool, ∀ b : Bool, ∃ j : Fin 4,
    j ≠ i ∧ j+1 ≠ i ∧ ∀ k : Fin 4,
      (∃ t : Fin 3, halfIndex d b t = k) ↔ k = i ∨ k = j ∨ k = j+1 := by decide

private theorem split_corner (g : Quad) (i : Fin 4) :
    ∃ d : Bool, ∀ b : Bool, ∃ j : Fin 4,
      g.v i ∉ segment ℝ (g.v j) (g.v (j+1)) ∧
      range (halfTriple g d b) = insert (g.v i) {g.v j, g.v (j+1)} := by
  obtain ⟨d,halves⟩ := opposite_sides i
  refine ⟨d,fun b => ?_⟩
  obtain ⟨j,left,right,which⟩ := halves b
  refine ⟨j,?_,?_⟩
  · intro h
    have endpt := (mem_extremePoints_iff_forall_segment.mp (g.corners i)).2
      _ (g.corners j).1 _ (g.corners (j+1)).1 h
    exact endpt.elim (fun e => left (g.inj e)) (fun e => right (g.inj e))
  · have indices : range (halfIndex d b) = {i,j,j+1} := by
      ext k
      exact which k
    have comp : halfTriple g d b = g.v ∘ halfIndex d b := by
      funext t
      rcases (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) t with rfl|rfl|rfl <;> rfl
    rw [comp,range_comp,indices,image_insert_eq,image_insert_eq,image_singleton]

theorem quad_pull (o : Rule) (g : Quad) :
    ∃ d : Bool, ∀ b : Bool, Pull o g.body (range (halfTriple g d b)) := by
  have hz : o.pick g.body ∈ g.body.extremePoints ℝ := o.mem ⟨_,g.corners 0⟩
  obtain ⟨i,hi⟩ := show o.pick g.body ∈ range g.v from extremePoints_convexHull_subset hz
  obtain ⟨d,halves⟩ := split_corner g i
  refine ⟨d,fun b => ?_⟩
  obtain ⟨j,miss,eq⟩ := halves b
  rw [hi] at miss eq
  rw [eq]
  exact Pull.step g.convex hz (g.sides j) miss (pull_edge o _ _)

#print axioms quad_pull
end PolyHex.Prescribed.Pulling
