import BoundaryTriangles
import PyramidFaces

/-! Geometric facet slots and a boundary budget for a compatible tetrahedralization. -/

namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- The face opposite vertex j uses exactly the three other vertices. -/
def opposite (v : Fin 4 → X) (j : Fin 4) :=
  convexHull ℝ (v '' (univ \ {j}))

section Tetrahedron

variable {v : Fin 4 → X} {S : Set X}

theorem opposite_vertex (hi : AffineIndependent ℝ v) (i j : Fin 4) :
    v i ∈ opposite v j ↔ i ≠ j := by
  constructor
  · intro h eq
    subst j
    exact hi.not_mem_affineSpan_diff i univ (convexHull_subset_affineSpan _ h)
  · intro ne
    exact subset_convexHull ℝ _ ⟨i,⟨mem_univ _,ne⟩,rfl⟩

theorem opposite_injective (hi : AffineIndependent ℝ v) : Function.Injective (opposite v) := by
  intro i j eq
  by_contra ne
  have h := (opposite_vertex hi i j).mpr ne
  rw [← eq] at h
  exact (opposite_vertex hi i i).mp h rfl

/-- A proper face misses some generator of the hull. -/
private theorem missing_vertex (h : ProperFace (Tet v) S) : ∃ j, v j ∉ S := by
  by_contra! all
  apply h.2.1
  refine Set.Subset.antisymm h.2.2.2.1 (convexHull_min ?_ h.2.2.1)
  rintro _ ⟨i,rfl⟩
  exact all i

private theorem fits_opposite (h : ProperFace (Tet v) S) {j : Fin 4} (miss : v j ∉ S) :
    S ⊆ opposite v j := by
  rw [PyramidFaces.generated_by_vertices h.2.2.1 h.2.2.2]
  apply convexHull_mono
  rintro x ⟨⟨i,rfl⟩, hx⟩
  exact ⟨i,⟨mem_univ _, fun eq => miss (eq ▸ hx)⟩,rfl⟩

theorem opposite_facet (hi : AffineIndependent ℝ v) (j : Fin 4) :
    Facet (Tet v) (opposite v j) := by
  have other : j+1 ≠ j := (by decide : ∀ i : Fin 4, i+1 ≠ i) j
  refine ⟨⟨⟨_,(opposite_vertex hi _ j).mpr other⟩, ?_, convex_convexHull ℝ _,
    PyramidFaces.subset_extreme hi (image_subset_range _ _)⟩, ?_⟩
  · intro eq
    have h : v j ∈ Tet v := subset_convexHull ℝ _ (mem_range_self j)
    rw [← eq] at h
    exact (opposite_vertex hi _ _).mp h rfl
  · intro U face sub
    obtain ⟨k,miss⟩ := missing_vertex face
    have eq : k = j := by
      by_contra ne
      exact miss (sub ((opposite_vertex hi k j).mpr ne))
    subst k
    exact Set.Subset.antisymm sub (fits_opposite face miss)

/-- Complete classification, including uniqueness of the omitted vertex. -/
theorem tet_facet_iff (hi : AffineIndependent ℝ v) (S : Set X) :
    Facet (Tet v) S ↔ ∃! j, opposite v j = S := by
  constructor
  · intro h
    obtain ⟨j,miss⟩ := missing_vertex h.1
    have eq := h.2 _ (opposite_facet hi j).1 (fits_opposite h.1 miss)
    exact ⟨j,eq.symm, fun k hk => opposite_injective hi (hk.trans eq)⟩
  · rintro ⟨j,rfl,_⟩
    exact opposite_facet hi j

end Tetrahedron

namespace Compatible

variable (tri : Compatible Q diag T)

def slot (s : Fin T × Fin 4) : Set X := opposite (tri.vertices s.1) s.2

theorem slot_facet (s : Fin T × Fin 4) :
    Facet (Tet (tri.vertices s.1)) (tri.slot s) :=
  opposite_facet (tri.independent s.1) s.2

theorem slots_iff (S : Set X) :
    (∃ s, tri.slot s = S) ↔ ∃ i, Facet (Tet (tri.vertices i)) S := by
  constructor
  · rintro ⟨s,rfl⟩
    exact ⟨s.1,tri.slot_facet s⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,eq,_⟩ := (tet_facet_iff (tri.independent i) S).mp hi
    exact ⟨⟨i,j⟩,eq⟩

/-- The geometric sets in the boundary slots are precisely the prescribed
    half-quadrilaterals. Several indices may be considered before choosing
    a witness for each triangle. -/
theorem boundary_slots_iff (S : Set X) :
    ((∃ s, tri.slot s = S) ∧ S ⊆ frontier K) ↔ ∃ i, Q.triangle diag i = S := by
  rw [tri.slots_iff, tri.skin]
  exact ⟨fun ⟨f,b,h⟩ => ⟨⟨f,b⟩,h.symm⟩, fun ⟨⟨f,b⟩,h⟩ => ⟨f,b,h.symm⟩⟩

theorem boundary_embedding :
    ∃ e : (Fin F × Bool) ↪ (Fin T × Fin 4),
      ∀ i, tri.slot (e i) = Q.triangle diag i := by
  have witness (i : Fin F × Bool) : ∃ s, tri.slot s = Q.triangle diag i :=
    ((tri.boundary_slots_iff _).mpr ⟨i,rfl⟩).1
  choose e he using witness
  have inj : Function.Injective e := by
    intro i j eq
    apply Q.triangle_injective diag
    rw [← he i, ← he j, eq]
  exact ⟨⟨e,inj⟩,he⟩

/-- Slots whose entire geometric face is not on the frontier cannot be
    used by the boundary embedding. Count them with full multiplicity. -/
theorem slot_budget :
    2 * F + Nat.card {s : Fin T × Fin 4 // ¬ tri.slot s ⊆ frontier K} ≤ 4 * T := by
  obtain ⟨e,he⟩ := tri.boundary_embedding
  let Unused := {s : Fin T × Fin 4 // ¬ tri.slot s ⊆ frontier K}
  have apart (i : Fin F × Bool) (s : Unused) : e i ≠ s.val := by
    intro eq
    apply s.property
    rw [← eq, he i]
    exact ((tri.boundary_slots_iff _).mpr ⟨i,rfl⟩).2
  let place : (Fin F × Bool) ⊕ Unused → Fin T × Fin 4 :=
    Sum.elim e (fun s => s.val)
  have inj : Function.Injective place := by
    rintro (i|i) (j|j) eq
    · exact congrArg Sum.inl (e.injective eq)
    · exact (apart i j eq).elim
    · exact (apart j i eq.symm).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  have space := Nat.card_le_card_of_injective place inj
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin F × Bool),
    Nat.card_eq_fintype_card (α := Fin T × Fin 4), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin] at space
  rw [Nat.mul_comm F 2, Nat.mul_comm T 4] at space
  exact space

include tri in
/-- No count ledger or connectivity assumption is required. -/
theorem face_bound : F ≤ 2*T := by
  have space := tri.slot_budget
  omega

end Compatible

#print axioms opposite_vertex
#print axioms opposite_injective
#print axioms opposite_facet
#print axioms tet_facet_iff
#print axioms Compatible.slot_facet
#print axioms Compatible.slots_iff
#print axioms Compatible.boundary_slots_iff
#print axioms Compatible.boundary_embedding
#print axioms Compatible.slot_budget
#print axioms Compatible.face_bound

end PolyHex.Prescribed
