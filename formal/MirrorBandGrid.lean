import MirrorBandPlanes
import CubeOutput
import HexFrontier
import BoundaryTriangles

/-!
# Triangulations of the four upper trapezoids

Use the same global edge numbering as for the unit cube. This allows
the boundary triangulation theorem to handle contacts between different
trapezoids as well as contacts along their chosen diagonals.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open CubeExample (cycle slots l r)
noncomputable section

private theorem indexed : ∀ f i, let j := slots f i
    (l j = cycle f i ∧ r j = cycle f (i+1)) ∨
    (r j = cycle f i ∧ l j = cycle f (i+1)) := by decide

set_option maxHeartbeats 800000 in
private theorem edge_index : ∀ i j,
    (l i = l j ∨ l i = r j) → (r i = l j ∨ r i = r j) → i = j := by decide

private theorem edge_ends (c : HexCell) (i j k : Corner)
    (h : c.corner i ∈ segment ℝ (c.corner j) (c.corner k)) : i = j ∨ i = k :=
  ((mem_extremePoints_iff_forall_segment.mp (c.extreme i)).2 _
    (c.inside j) _ (c.inside k) h).imp (fun e => (c.injective e).symm)
      (fun e => (c.injective e).symm)

def boundaryGrid {p : Corner → X} (P : HexSupport.Planes p) :
    Grid P.certified.cell.body 6 12 where
  quad := P.certified.face
  edges i := (p (l i),p (r i))
  face_edge := slots
  distinct := CubeExample.grid.distinct
  twice := CubeExample.grid.twice
  ends := by
    intro f i
    rcases indexed f i with ⟨a,b⟩|⟨b,a⟩
    · exact Or.inl (Prod.ext (congrArg p a) (congrArg p b))
    · exact Or.inr (Prod.ext (congrArg p a) (congrArg p b))
  different := by
    intro i j h
    change segment ℝ (p (l i)) (p (r i)) = segment ℝ (p (l j)) (p (r j)) at h
    apply edge_index i j
    · exact edge_ends P.cell (l i) (l j) (r j) (h.subset (left_mem_segment ℝ _ _))
    · exact edge_ends P.cell (r i) (l j) (r j) (h.subset (right_mem_segment ℝ _ _))
  unique := P.certified.distinct
  meet f g := ((P.side_extreme f).inter (P.side_extreme g)).mono
    (P.side_extreme f).1 inter_subset_left
  skin := by
    intro x
    rw [P.certified.frontier_eq,mem_iUnion]

def diagonal : Fin 6 → Bool := ![true,false,true,false,false,false]

def slot (i : Fin 4 × Bool) : Fin 6 × Bool :=
  (side i.1,if diagonal (side i.1) then i.2 else !i.2)

theorem slot_injective : Function.Injective slot :=
  fun i j => (by decide : ∀ i j, slot i = slot j → i = j) i j

namespace Model
variable (D : Model)

/-- The ordered triples of §5.1. False is the triangle on the upper
edge, true the triangle on the mirror edge. -/
def triple (k : Fin 4 × Bool) : Fin 3 → X :=
  if k.2 then ![D.hi (even k.1),mid (odd k.1),mid (even k.1)]
  else ![D.hi (even k.1),D.hi (odd k.1),mid (odd k.1)]

def triangle (k : Fin 4 × Bool) : Set X := Tri (D.triple k)

theorem triangle_false (i : Fin 4) :
    D.triangle (i,false) = convexHull ℝ {D.hi (even i),D.hi (odd i),mid (odd i)} := by
  apply congrArg (convexHull ℝ)
  change range ![D.hi (even i),D.hi (odd i),mid (odd i)] = _
  ext x
  simp only [mem_range,Fin.exists_fin_succ,IsEmpty.exists_iff,or_false,mem_insert_iff,
    mem_singleton_iff,Matrix.cons_val_zero,Matrix.cons_val_succ,eq_comm]

theorem triangle_true (i : Fin 4) :
    D.triangle (i,true) = convexHull ℝ {D.hi (even i),mid (odd i),mid (even i)} := by
  apply congrArg (convexHull ℝ)
  change range ![D.hi (even i),mid (odd i),mid (even i)] = _
  ext x
  simp only [mem_range,Fin.exists_fin_succ,IsEmpty.exists_iff,or_false,mem_insert_iff,
    mem_singleton_iff,Matrix.cons_val_zero,Matrix.cons_val_succ,eq_comm]

theorem triangle_eq (k : Fin 4 × Bool) :
    D.triangle k = (boundaryGrid (D.planes false)).triangle diagonal (slot k) := by
  obtain ⟨i,b⟩ := k
  change D.triangle (i,b) = halfQuad (D.panel i) (diagonal (side i))
    (if diagonal (side i) then b else !b)
  have e : diagonal (side i) = decide (i = 0 ∨ i = 3) := by revert i; decide
  rw [e,halfQuad,D.panel_vertex]
  by_cases h : i = 0 ∨ i = 3
  · rw [if_pos h,decide_eq_true h]
    cases b
    · rw [D.triangle_false]
      change _ = convexHull ℝ {mid (odd i),D.hi (odd i),D.hi (even i)}
      congr 1
      ext x
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    · rw [D.triangle_true]
      change _ = convexHull ℝ {mid (odd i),mid (even i),D.hi (even i)}
      congr 1
      ext x
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
  · rw [if_neg h,decide_eq_false h]
    cases b
    · rw [D.triangle_false]
      change _ = convexHull ℝ {mid (odd i),D.hi (odd i),D.hi (even i)}
      congr 1
      ext x
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto
    · rw [D.triangle_true]
      change _ = convexHull ℝ {mid (odd i),mid (even i),D.hi (even i)}
      congr 1
      ext x
      simp only [mem_insert_iff,mem_singleton_iff]
      tauto

theorem panel_cover (i : Fin 4) : D.triangle (i,false) ∪ D.triangle (i,true) =
    (D.panel i).body := by
  rw [D.triangle_eq,D.triangle_eq]
  change halfQuad (D.panel i) (diagonal (side i))
      (if diagonal (side i) then false else true) ∪
    halfQuad (D.panel i) (diagonal (side i))
      (if diagonal (side i) then true else false) = _
  cases diagonal (side i)
  · rw [union_comm]
    exact halfQuad_union _ _
  · exact halfQuad_union _ _

theorem triangle_sub (k : Fin 4 × Bool) : D.triangle k ⊆ (D.panel k.1).body := by
  rw [D.triangle_eq]
  exact halfQuad_subset _ _ _

theorem triangle_contact (k l : Fin 4 × Bool) :
    IsExtreme ℝ (D.triangle k) (D.triangle k ∩ D.triangle l) := by
  rw [D.triangle_eq,D.triangle_eq]
  exact Grid.triangle_contact _ _ _ _

theorem triangle_injective : Function.Injective D.triangle := by
  intro k l h
  rw [D.triangle_eq,D.triangle_eq] at h
  exact slot_injective (Grid.triangle_injective _ _ h)

theorem surface_triangles : Reflection.flat '' Reflection.surface D.supports =
    D.cap.body ∪ ⋃ i, D.triangle i := by
  rw [D.surface_eq]
  congr 1
  apply Subset.antisymm
  · refine iUnion_subset (fun i => ?_)
    rw [← D.panel_cover]
    exact union_subset (subset_iUnion _ _) (subset_iUnion _ _)
  · exact iUnion_subset (fun k => (D.triangle_sub k).trans (subset_iUnion (fun i => (D.panel i).body) k.1))

#print axioms triple
#print axioms triangle
#print axioms triangle_false
#print axioms triangle_true
#print axioms triangle_eq
#print axioms panel_cover
#print axioms triangle_sub
#print axioms triangle_contact
#print axioms triangle_injective
#print axioms surface_triangles
end Model
#print axioms boundaryGrid
#print axioms diagonal
#print axioms slot
#print axioms slot_injective
end
end PolyHex.MirrorBand
