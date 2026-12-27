import DiagonalCenter
import CompatibleRefinement

/-!
# Exterior traces of a cone over a prescribed triangle

An interior apex is invisible to every supporting trace on the boundary.
Consequently an existing cone is unaffected by later insertions on other
quadrilateral diagonals.
-/

namespace PolyHex.Prescribed.Compatible
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Compatible Q diag T) (i : Fin T) (j : Fin F × Bool) {z : X}

theorem cone_frontier (hz : z ∈ interior K)
    (eq : Tet (t.vertices i) = convexHull ℝ (insert z (Q.triangle diag j))) :
    Tet (t.vertices i) ∩ frontier K = Q.triangle diag j := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx,bd⟩
    obtain ⟨k,hit⟩ := (Q.triangle_skin diag x).mp bd
    have ex := t.trace i k
    have cv : Convex ℝ (Tet (t.vertices i) ∩ Q.triangle diag k) :=
      (convex_convexHull ℝ _).inter (halfQuad_convex _ _ _)
    have inside : x ∈ Tet (t.vertices i) ∩ Q.triangle diag k := ⟨hx,hit⟩
    rw [eq] at ex cv inside
    rw [PyramidFaces.generated_by_vertices cv ex] at inside
    refine convexHull_min ?_ (halfQuad_convex (Q.quad j.1) (diag j.1) j.2) inside
    rintro y ⟨(rfl|base),_,hy⟩
    · exact (((Q.triangle_skin diag _).mpr ⟨k,hy⟩).2 hz).elim
    · exact base
  · intro x hx
    refine ⟨?_,(Q.triangle_skin diag x).mpr ⟨j,hx⟩⟩
    rw [eq]
    exact subset_convexHull ℝ _ (mem_insert_of_mem _ hx)

theorem cone_diagonal (g : Fin F) (hz : z ∈ interior K)
    (eq : Tet (t.vertices i) = convexHull ℝ (insert z (Q.triangle diag j))) :
    Q.diagPoint diag g ∈ Tet (t.vertices i) ↔ j.1 = g := by
  rw [← Q.diag_through diag g j,← t.cone_frontier i j hz eq]
  exact ⟨fun h => ⟨h,Q.diag_frontier diag g⟩,fun h => h.1⟩

theorem cone_misses (g : Fin F) (hz : z ∈ interior K)
    (eq : Tet (t.vertices i) = convexHull ℝ (insert z (Q.triangle diag j)))
    (ne : j.1 ≠ g) : Q.diagPoint diag g ∉ Tet (t.vertices i) :=
  fun hit => ne ((t.cone_diagonal i j g hz eq).mp hit)

/-- Every vertex other than the apex belongs to the prescribed triangle. -/
theorem cone_vertices
    (eq : Tet (t.vertices i) = convexHull ℝ (insert z (Q.triangle diag j))) :
    range (t.vertices i) ⊆ insert z (Q.triangle diag j) := by
  intro x hx
  have ex : x ∈ (Tet (t.vertices i)).extremePoints ℝ := by
    rw [Tet,FlagContact.simplex_vertices (t.independent i)]
    exact hx
  rw [eq] at ex
  exact extremePoints_convexHull_subset ex

theorem cone_apex (hz : z ∈ interior K)
    (eq : Tet (t.vertices i) = convexHull ℝ (insert z (Q.triangle diag j))) :
    z ∈ range (t.vertices i) := by
  by_contra miss
  have sub : range (t.vertices i) ⊆ Q.triangle diag j := by
    intro x hx
    rcases t.cone_vertices i j eq hx with rfl | h
    · exact (miss hx).elim
    · exact h
  have hit : z ∈ Tet (t.vertices i) := by
    rw [eq]
    exact subset_convexHull ℝ _ (mem_insert _ _)
  have base : z ∈ Q.triangle diag j := convexHull_min sub (halfQuad_convex _ _ _) hit
  exact ((Q.triangle_skin diag _).mpr ⟨j,base⟩).2 hz

theorem cone_interior_vertex (hz : z ∈ interior K)
    (eq : Tet (t.vertices i) = convexHull ℝ (insert z (Q.triangle diag j))) :
    range (t.vertices i) ∩ interior K = {z} := by
  refine Set.Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨t.cone_apex i j hz eq,hz⟩)
  rintro x ⟨hx,hi⟩
  rcases t.cone_vertices i j eq hx with h|h
  · exact h
  · exact (((Q.triangle_skin diag _).mpr ⟨j,h⟩).2 hi).elim

#print axioms cone_frontier
#print axioms cone_diagonal
#print axioms cone_misses
#print axioms cone_vertices
#print axioms cone_apex
#print axioms cone_interior_vertex

end PolyHex.Prescribed.Compatible
