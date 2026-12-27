import CenterSplit

/-!
# Contacts across the boundary of a split tetrahedron

The two centers may be chosen independently. A child sees any other
parent only through its retained base, even for edge and vertex contacts.
-/

namespace PolyHex.Prescribed.CenterSplit
open Set Cubical
variable {A B : Set X} {w u : Fin 4 → X} {v z : X}

theorem away (ab : IsExtreme ℝ A (A ∩ B)) (ba : IsExtreme ℝ B (B ∩ A))
    (ne : A ≠ B) (hv : v ∈ interior A) : v ∉ B := by
  intro hit
  have eq := FacetGeometry.extreme_interior ab hv ⟨interior_subset hv,hit⟩
  have sub : A ⊆ B := eq.symm.subset.trans inter_subset_right
  have rev := FacetGeometry.extreme_interior ba (interior_mono sub hv)
    ⟨hit,interior_subset hv⟩
  exact ne (eq.symm.trans ((inter_comm _ _).trans rev))

variable (hw : AffineIndependent ℝ w) (hv : v ∈ interior (Tet w))
include hw hv

theorem mixed_eq (wb : IsExtreme ℝ (Tet w) (Tet w ∩ B))
    (bw : IsExtreme ℝ B (B ∩ Tet w)) (ne : Tet w ≠ B) (a : Fin 4) :
    Tet (insertTet w v a) ∩ B = opposite w a ∩ B := by
  have f := (opposite_facet hw a).1
  rw [insertTet_hull,← Cone.cone_hull v f.2.2.1,inter_comm,
    Insertion.mixed (convex_convexHull ℝ _) wb f.2.2.2
      (interior_subset hv) (away wb bw ne hv),inter_comm]

theorem mixed_contact (wb : IsExtreme ℝ (Tet w) (Tet w ∩ B))
    (bw : IsExtreme ℝ B (B ∩ Tet w)) (ne : Tet w ≠ B) (a : Fin 4) :
    IsExtreme ℝ (Tet (insertTet w v a)) (Tet (insertTet w v a) ∩ B) ∧
    IsExtreme ℝ B (B ∩ Tet (insertTet w v a)) := by
  refine ⟨face_trace wb (subset hw hv a),?_⟩
  rw [inter_comm,mixed_eq hw hv wb bw ne]
  exact (patch_restrict (opposite_facet hw a).1.2.2.2 wb bw).2

variable (hu : AffineIndependent ℝ u) (hz : z ∈ interior (Tet u))
  (wu : IsExtreme ℝ (Tet w) (Tet w ∩ Tet u))
  (uw : IsExtreme ℝ (Tet u) (Tet u ∩ Tet w)) (ne : Tet w ≠ Tet u)
include hu hz wu uw ne

theorem cross_eq (a b : Fin 4) :
    Tet (insertTet w v a) ∩ Tet (insertTet u z b) = opposite w a ∩ opposite u b := by
  refine Subset.antisymm ?_ (inter_subset_inter
    (outer hw hv a).1.2.2.2.1 (outer hu hz b).1.2.2.2.1)
  rintro x ⟨xw,xu⟩
  exact ⟨((mixed_eq hw hv wu uw ne a).subset ⟨xw,subset hu hz b xu⟩).1,
    ((mixed_eq hu hz uw wu ne.symm b).subset ⟨xu,subset hw hv a xw⟩).1⟩

theorem cross_contact (a b : Fin 4) :
    IsExtreme ℝ (Tet (insertTet w v a))
      (Tet (insertTet w v a) ∩ Tet (insertTet u z b)) ∧
    IsExtreme ℝ (Tet (insertTet u z b))
      (Tet (insertTet u z b) ∩ Tet (insertTet w v a)) :=
  ⟨face_trace (mixed_contact hu hz uw wu ne.symm b).2 (subset hw hv a),
    face_trace (mixed_contact hw hv wu uw ne a).2 (subset hu hz b)⟩

#print axioms away
#print axioms mixed_eq
#print axioms mixed_contact
#print axioms cross_eq
#print axioms cross_contact

end PolyHex.Prescribed.CenterSplit
