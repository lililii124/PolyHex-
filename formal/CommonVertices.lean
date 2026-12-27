import MappedRest
import CenterContact
import MarkedContacts

/-!
# The common vertices of two tetrahedra in the closed remainder

Every intersection is the hull of the shared vertices. At most three
are shared by two distinct tetrahedra. Both statements also hold at
contacts with a different parent.
-/
namespace PolyHex.TetCover
open Set Cubical Prescribed
variable {n : ℕ} {R : Set X} (C : TetCover n R)

theorem inside_vertex {x} {i} (h : x ∈ range (C.v i)) : x ∈ Tet (C.v i) :=
  subset_convexHull ℝ _ h

theorem strict_private (i) (x) (hx : x ∈ interior (Tet (C.v i))) (j)
    (hy : x ∈ Tet (C.v j)) : j = i := by
  by_contra ne
  exact CenterSplit.away (C.meet i j) (C.meet j i)
    (fun e => ne (C.unique e).symm) hx hy

theorem vertex_transfer {x} {i j} (h : x ∈ range (C.v i))
    (hit : x ∈ Tet (C.v j)) : x ∈ range (C.v j) := by
  have a := PyramidFaces.subset_extreme (C.rank i) (singleton_subset_iff.mpr h)
  rw [convexHull_singleton] at a
  have e := (C.meet j i).trans
    (a.mono inter_subset_right (singleton_subset_iff.mpr ⟨hit,C.inside_vertex h⟩))
  exact extremePoints_convexHull_subset (isExtreme_singleton.mp e)

theorem vertices_meet (i j) :
    Tet (C.v i) ∩ Tet (C.v j) = convexHull ℝ (range (C.v i) ∩ range (C.v j)) := by
  unfold Tet
  rw [PyramidFaces.generated_by_vertices
    ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)) (C.meet i j)]
  apply congrArg (convexHull ℝ)
  exact Subset.antisymm (fun _ h => ⟨h.1,C.vertex_transfer h.1 h.2.2⟩)
    (fun _ h => ⟨h.1,C.inside_vertex h.1,C.inside_vertex h.2⟩)

theorem shared_bound {i j} (ne : i ≠ j) :
    (range (C.v i) ∩ range (C.v j)).ncard < 4 := by
  have sub : range (C.v i) ∩ range (C.v j) ⊂ range (C.v i) := by
    refine ⟨inter_subset_left,fun h => ?_⟩
    have inc : Tet (C.v i) ⊆ Tet (C.v j) := convexHull_mono (h.trans inter_subset_right)
    have hit := CenterSplit.center_mem (C.rank i)
    exact ne (C.strict_private i _ hit j (inc (interior_subset hit))).symm
  have count := ncard_lt_ncard sub (finite_range _)
  have size : (range (C.v i)).ncard = 4 := by
    rw [← image_univ,ncard_image_of_injective _ (C.rank i).injective,ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  exact count.trans_eq size

#print axioms inside_vertex
#print axioms strict_private
#print axioms vertex_transfer
#print axioms vertices_meet
#print axioms shared_bound
end PolyHex.TetCover
