import PeakMixed
import CoarseRegions
import TrianglePlanes

/-!
# Incidences at triangular facets of a coarse subdivision
-/
namespace PolyHex.Prescribed.TriangleNeighbors
open Set Cubical

variable {K C E : Set X} {x : X}

/-- Finiteness excludes all regions missing the test point at once. -/
theorem second {ι : Type} [Finite ι] (R : ι → Set X)
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ R i) (cl : ∀ i, IsClosed (R i))
    (i : ι) (h : ProperFace (R i) E) (hx : x ∈ E) (inside : x ∈ interior K) :
    ∃ j, j ≠ i ∧ x ∈ R j := by
  by_contra no
  let A := ⋃ j : {j // j ≠ i}, R j.val
  have closed : IsClosed A := isClosed_iUnion_of_finite (fun j => cl j.val)
  have miss : x ∈ Aᶜ := by
    intro hit
    obtain ⟨j,hj⟩ := mem_iUnion.mp hit
    exact no ⟨j.val,j.property,hj⟩
  have sub : interior K ∩ Aᶜ ⊆ R i := by
    rintro y ⟨hy,out⟩
    obtain ⟨j,hj⟩ := (cover y).mp (interior_subset hy)
    by_cases e : j = i
    · exact e ▸ hj
    · exact (out (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)).elim
  have inner := interior_maximal sub (isOpen_interior.inter closed.isOpen_compl)
  exact h.2.1 (FacetGeometry.extreme_interior h.2.2.2 (inner ⟨inside,miss⟩) hx)

/-- Any triangular face of a nondegenerate tetrahedron is maximal. -/
theorem facet {w : Fin 4 → X} {t : Fin 3 → X}
    (iw : AffineIndependent ℝ w) (it : AffineIndependent ℝ t)
    (ex : IsExtreme ℝ (Tet w) (Tri t)) : Facet (Tet w) (Tri t) := by
  have sub := ex.extremePoints_subset_extremePoints
  rw [Tri,Tet,FlagContact.simplex_vertices it,FlagContact.simplex_vertices iw] at sub
  have left : (range t).ncard = 3 := by
    rw [← image_univ,ncard_image_of_injective _ it.injective,ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  have right : (range w).ncard = 4 := by
    rw [← image_univ,ncard_image_of_injective _ iw.injective,ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  have miss : ¬ range w ⊆ range t := by
    intro rev
    have le := ncard_le_ncard rev (finite_range t)
    rw [left,right] at le
    exact (by decide : ¬4 ≤ 3) le
  obtain ⟨_,⟨a,rfl⟩,ha⟩ := not_subset.mp miss
  have small : range t ⊆ w '' (univ \ {a}) := by
    intro y hy
    obtain ⟨b,rfl⟩ := sub hy
    exact ⟨b,⟨mem_univ _,fun eq => ha (eq ▸ hy)⟩,rfl⟩
  have count : (w '' (univ \ {a})).ncard = 3 := by
    rw [ncard_image_of_injective _ iw.injective,ncard_diff_singleton_of_mem (mem_univ a),
      ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]
  have eq := eq_of_subset_of_ncard_le small (count.trans left.symm).le ((toFinite _).image w)
  rw [Tri,eq]
  exact opposite_facet iw a

#print axioms second
#print axioms facet

end PolyHex.Prescribed.TriangleNeighbors
