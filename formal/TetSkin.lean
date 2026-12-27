import TetSeal
import TrimTets

/-!
# The boundary of a finite union of tetrahedra

Away from the edges, any boundary point lies on an unshared face.
Every ball about a boundary point also contains a boundary point off
all edges, since a segment avoiding the edges can join an interior
point to an exterior point in the ball.
-/
namespace PolyHex.Prescribed
open Set Cubical

private theorem frontier_of_thin_exception {A D E : Set X}
    (reg : closure (interior A) = A) (cl : IsClosed D) (thin : Thin E)
    (away : frontier A \ E ⊆ D) : frontier A ⊆ D := by
  have closed : IsClosed A := reg ▸ isClosed_closure
  intro x hx
  by_contra miss
  obtain ⟨r,pos,off⟩ := Metric.isOpen_iff.mp cl.isOpen_compl x miss
  have bx : x ∈ Metric.ball x r := Metric.mem_ball_self pos
  have inner : x ∈ closure (interior A) := reg.symm.subset (closed.frontier_subset hx)
  have outer : x ∈ closure Aᶜ := by rw [closure_compl]; exact hx.2
  obtain ⟨w,free,bw,hw⟩ := thin.dense.exists_mem_open (Metric.isOpen_ball.inter isOpen_interior)
    (mem_closure_iff.mp inner _ Metric.isOpen_ball bx)
  obtain ⟨z,clear,bz,hz⟩ := (thin.avoid free).exists_mem_open
    (Metric.isOpen_ball.inter closed.isOpen_compl) (mem_closure_iff.mp outer _ Metric.isOpen_ball bx)
  have path : segment ℝ w z ⊆ Metric.ball x r := (convex_ball x r).segment_subset bw bz
  have cover : segment ℝ w z ⊆ A ∪ (interior A)ᶜ := by
    intro y _
    by_cases hy : y ∈ A
    · exact Or.inl hy
    · exact Or.inr (fun h => hy (interior_subset h))
  obtain ⟨y,seg,ya,out⟩ := isPreconnected_closed_iff.mp (convex_segment w z).isPreconnected
    A (interior A)ᶜ closed isOpen_interior.isClosed_compl cover
    ⟨w,left_mem_segment ℝ w z,interior_subset hw⟩
    ⟨z,right_mem_segment ℝ w z,fun h => hz (interior_subset h)⟩
  exact off (path seg) (away ⟨⟨subset_closure ya,out⟩,disjoint_left.mp clear seg⟩)

open TetSeal in
theorem tet_skin {ι : Type} [Finite ι] {D : Set X} (a : ι → Fin 4 → X)
    (cl : IsClosed D) (ind : ∀ i, AffineIndependent ℝ (a i))
    (meet : ∀ i j, IsExtreme ℝ (Tet (a i)) (Tet (a i) ∩ Tet (a j)))
    (unique : Function.Injective (fun i => Tet (a i)))
    (hs : ∀ i k, opposite (a i) k ⊆ D ∨
      ∃ j, j ≠ i ∧ opposite (a i) k ⊆ Tet (a j)) :
    frontier (⋃ i, Tet (a i)) ⊆ D := by
  have closed (i : ι) : IsClosed (Tet (a i)) := (finite_range (a i)).isClosed_convexHull
  have reg := Residue.regular_union (fun i => Tet (a i)) closed
    (fun _ => convex_convexHull ℝ _) (fun i => ⟨_,CenterSplit.center_mem (ind i)⟩)
  refine frontier_of_thin_exception reg cl (thin_edges a) ?_
  rintro x ⟨hx,free⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((isClosed_iUnion_of_finite closed).frontier_subset hx)
  have inc := subset_iUnion (fun j => Tet (a j)) i
  obtain ⟨k,hk⟩ := boundary (ind i) hi (fun h => hx.2 (interior_mono inc h))
  rcases hs i k with outer|⟨j,ne,shared⟩
  · exact outer hk
  · exact (hx.2 (inside_pair a ind meet unique free ne hi (shared hk))).elim

#print axioms TetSeal.edges
#print axioms TetSeal.thin_edges
#print axioms TetSeal.boundary
#print axioms TetSeal.inside_pair
#print axioms tet_skin
end PolyHex.Prescribed
