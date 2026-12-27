import Residue
import CenterContact

/-!
# Removing temporary tetrahedra from a closed cover

A finite family of retained tetrahedra has closed union. Each retained
tetrahedron is the closure of its own interior. These two facts allow
the temporary tetrahedra to share faces, edges and vertices with the
retained family when the closed remainder is recovered.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {I J L : Type} {P U : Set X}

/-- The interior of one mesh cell is disjoint from every other closed cell.
The contact test is used in both directions. -/
theorem tet_mesh_disjoint {w : L → Fin 4 → X}
    (meet : ∀ i j, IsExtreme ℝ (Tet (w i)) (Tet (w i) ∩ Tet (w j)))
    (inj : Function.Injective (fun i => Tet (w i))) {i j : L} (ne : i ≠ j) :
    Disjoint (interior (Tet (w i))) (Tet (w j)) :=
  disjoint_left.mpr (fun _ hx => CenterSplit.away (meet i j) (meet j i)
    (fun eq => ne (inj eq)) hx)

variable [Finite I] {a : I → Fin 4 → X} {c : J → Fin 4 → X}

/-- Direct version for an arbitrary removed set. -/
theorem trim_tets_of_disjoint (ind : ∀ i, AffineIndependent ℝ (a i))
    (cover : P = (⋃ i, Tet (a i)) ∪ U)
    (sep : ∀ i, Disjoint (interior (Tet (a i))) U) :
    closure (interior P \ U) = ⋃ i, Tet (a i) := by
  have cl (i : I) : IsClosed (Tet (a i)) := (finite_range _).isCompact_convexHull.isClosed
  refine Subset.antisymm (closure_minimal ?_ (isClosed_iUnion_of_finite cl)) (iUnion_subset ?_)
  · rintro x ⟨xp,xu⟩
    exact (cover.subset (interior_subset xp)).resolve_right xu
  · intro i
    have sub : Tet (a i) ⊆ P := (subset_iUnion (fun j => Tet (a j)) i).trans
      (subset_union_left.trans cover.symm.subset)
    have full : (interior (Tet (a i))).Nonempty := ⟨_,CenterSplit.center_mem (ind i)⟩
    have reg := Residue.regular_convex (cl i) (convex_convexHull ℝ _) full
    exact reg.symm.subset.trans (closure_mono (fun _ hx =>
      ⟨interior_mono sub hx,disjoint_left.mp (sep i) hx⟩))

/-- Only cross-family disjointness and the two exact covers are needed. -/
theorem trim_tets (ind : ∀ i, AffineIndependent ℝ (a i))
    (cover : P = (⋃ i, Tet (a i)) ∪ U) (temp : U = ⋃ j, Tet (c j))
    (sep : ∀ i j, Disjoint (interior (Tet (a i))) (Tet (c j))) :
    closure (interior P \ U) = ⋃ i, Tet (a i) := by
  apply trim_tets_of_disjoint ind cover
  intro i
  apply disjoint_left.mpr
  intro x hx hit
  obtain ⟨j,hj⟩ := mem_iUnion.mp (temp.subset hit)
  exact disjoint_left.mp (sep i j) hx hj

/-- With a single mesh on the sum type the cross-family test is automatic.
For two separate input lists take w to be their sum eliminator. -/
theorem trim_tet_mesh {w : I ⊕ J → Fin 4 → X}
    (ind : ∀ i, AffineIndependent ℝ (w (.inl i)))
    (cover : P = ⋃ k, Tet (w k)) (temp : U = ⋃ j, Tet (w (.inr j)))
    (meet : ∀ i j, IsExtreme ℝ (Tet (w i)) (Tet (w i) ∩ Tet (w j)))
    (inj : Function.Injective (fun i => Tet (w i))) :
    closure (interior P \ U) = ⋃ i, Tet (w (.inl i)) := by
  refine trim_tets (a := fun i => w (.inl i)) (c := fun j => w (.inr j)) ind ?_ temp ?_
  · rw [cover,iUnion_sum,temp]
  · exact fun i j => tet_mesh_disjoint meet inj (Sum.inl_ne_inr (a := i) (b := j))

#print axioms tet_mesh_disjoint
#print axioms trim_tets_of_disjoint
#print axioms trim_tets
#print axioms trim_tet_mesh

end PolyHex.Prescribed
