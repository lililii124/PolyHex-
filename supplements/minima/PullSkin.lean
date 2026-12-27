import BoundaryJoint
import RecoverFacets

/-!
# Exact recovery of the boundary after pulling

The tetrahedra need not initially be indexed without repetition. Keep
one representative of each geometric tetrahedron. The common vertex
formula for its intersection with any prescribed triangle rules out
extra vertices, so the clean refinement theorem recovers the entire
boundary with exactly the selected diagonals.
-/

namespace PolyHex.Prescribed.Pulling
open Set Cubical

private theorem representatives {α : Type} {n : ℕ} (A : Fin n → α) :
    ∃ m, m ≤ n ∧ ∃ r : Fin m → Fin n,
      Function.Injective (fun i => A (r i)) ∧ ∀ j, ∃ i, A (r i) = A j := by
  classical
  let e := (Fintype.equivFin (range A)).symm
  have mem (i) : ∃ j, A j = (e i).val := (e i).property
  choose r hr using mem
  have inj : Function.Injective (fun i => A (r i)) := by
    intro i j eq
    exact e.injective (Subtype.ext ((hr i).symm.trans (eq.trans (hr j))))
  refine ⟨_,?_,r,inj,?_⟩
  · have hi : Function.Injective r := fun _ _ eq => inj (congrArg A eq)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r hi
  · intro j
    refine ⟨e.symm ⟨A j,mem_range_self j⟩,?_⟩
    rw [hr,e.apply_symm_apply]

theorem of_cover {K : Set X} {F q n : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
    (k : Domain K) (v : Fin n → Fin 4 → X) (ind : ∀ i, AffineIndependent ℝ (v i))
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ Tet (v i))
    (meet : ∀ i j, Tet (v i) ∩ Tet (v j) = convexHull ℝ (range (v i) ∩ range (v j)))
    (trace : ∀ i f b, Tet (v i) ∩ halfQuad (Q.quad f) (diag f) b =
      convexHull ℝ (range (v i) ∩ range (halfTriple (Q.quad f) (diag f) b))) :
    ∃ m, m ≤ n ∧ Nonempty (Compatible Q diag m) := by
  obtain ⟨m,bound,r,inj,onto⟩ := representatives (fun i => Tet (v i))
  let t : Refined Q diag m := {
    vertices := fun i => v (r i)
    independent := fun i => ind (r i)
    nodup := inj
    cover := by
      intro x
      rw [cover]
      constructor
      · rintro ⟨j,hj⟩
        obtain ⟨i,eq⟩ := onto j
        exact ⟨i,eq.symm ▸ hj⟩
      · rintro ⟨i,hi⟩
        exact ⟨r i,hi⟩
    contact := by
      intro i j
      rw [meet]
      exact FlagContact.vertex_face (ind _) inter_subset_left
    trace := by
      intro i j
      rw [Grid.triangle,trace]
      exact FlagContact.vertex_face (ind _) inter_subset_left }
  have clean : t.Clean := by
    intro i a j hit
    have extreme : v (r i) a ∈ (Tet (v (r i))).extremePoints ℝ := by
      rw [Tet,FlagContact.simplex_vertices (ind _)]
      exact mem_range_self _
    have sub : Tet (v (r i)) ∩ Q.triangle diag j ⊆ Tet (v (r i)) := inter_subset_left
    have vertex := inter_extremePoints_subset_extremePoints_of_subset sub
      ⟨⟨extreme.1,hit⟩,extreme⟩
    rw [Grid.triangle,trace] at vertex
    exact (extremePoints_convexHull_subset vertex).2
  exact ⟨m,bound,⟨t.compatible k clean⟩⟩

#print axioms of_cover
end PolyHex.Prescribed.Pulling
