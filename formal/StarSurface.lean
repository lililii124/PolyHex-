import StarLink

/-!
# The boundary of a closed star

The opposite faces and the portion of the prescribed surface incident to
the vertex cover the entire frontier. The two pieces may meet. No visibility
or manifold hypothesis is needed for this description.
-/

namespace PolyHex.Prescribed.Refined
open Set Cubical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T) {v x : X}

/-- The part of the closed star lying in original triangles through v. -/
def disk (v : X) : Set X :=
  {x | x ∈ t.star v ∧ ∃ j, v ∈ Q.triangle diag j ∧ x ∈ Q.triangle diag j}

theorem disk_subset (v : X) : t.disk v ⊆ t.star v := fun _ h => h.1

theorem disk_skin (v : X) : t.disk v ⊆ frontier K := by
  rintro x ⟨_,j,_,hx⟩
  exact (Q.triangle_skin diag x).mpr ⟨j,hx⟩

theorem disk_frontier (v : X) : t.disk v ⊆ frontier (t.star v) :=
  fun _ hx => ⟨subset_closure hx.1,fun hi => (t.disk_skin v hx).2
    (interior_mono (t.star_subset v) hi)⟩

/-- No point of an opposite facet admits a further step inside the star
    along the ray from its apex. Such a step would first be forced into
    the original tetrahedron and then put its apex on the opposite facet. -/
theorem opposite_last (i : Fin T) (a : Fin 4) (hx : x ∈ opposite (t.vertices i) a)
    {y : X} (hy : y ∈ t.star (t.vertices i a)) :
    x ∉ openSegment ℝ (t.vertices i a) y := by
  intro seg
  obtain ⟨j,hv,hy⟩ := hy
  have ex := (t.link_facet i a).1.2.2.2
  have xj : x ∈ Tet (t.vertices j) := (convex_convexHull ℝ _).openSegment_subset hv hy seg
  have yi := ((t.contact j i).2 hv hy ⟨xj,ex.1 hx⟩ seg).2.2
  have vi : t.vertices i a ∈ Tet (t.vertices i) :=
    subset_convexHull ℝ _ (mem_range_self a)
  have hit := (ex.2 vi yi hx seg).1
  exact (opposite_vertex (t.independent i) a a).mp hit rfl

theorem opposite_frontier (i : Fin T) (a : Fin 4) :
    opposite (t.vertices i) a ⊆ frontier (t.star (t.vertices i a)) := by
  intro x hx
  refine ⟨subset_closure (t.link_subset_star i a hx),?_⟩
  intro hi
  obtain ⟨r,hr,step⟩ := PlaneCut.small_step isOpen_interior hi (x - t.vertices i a)
  exact t.opposite_last i a hx (interior_subset step) (PlaneCut.extend_segment _ _ hr)

/-- Reattaching the omitted vertex recovers exactly the original cell. -/
theorem tet_of_opposite (p : Fin 4 → X) (a : Fin 4) :
    Tet p = convexHull ℝ (insert (p a) (opposite p a)) := by
  rw [Tet,opposite,PyramidFaces.insert_hull]
  apply congrArg (convexHull ℝ)
  refine Subset.antisymm ?_ (insert_subset_iff.mpr ⟨mem_range_self _,image_subset_range _ _⟩)
  rintro _ ⟨b,rfl⟩
  by_cases eq : b = a
  · exact mem_insert_iff.mpr (.inl (congrArg p eq))
  · exact mem_insert_iff.mpr (.inr ⟨b,⟨mem_univ _,eq⟩,rfl⟩)

theorem opposite_nodup {i j : Fin T} {a b : Fin 4}
    (ha : t.vertices i a = v) (hb : t.vertices j b = v)
    (eq : opposite (t.vertices i) a = opposite (t.vertices j) b) :
    i = j ∧ a = b := by
  have he : Tet (t.vertices i) = Tet (t.vertices j) := by
    rw [tet_of_opposite _ a,tet_of_opposite (t.vertices j) b,ha,hb,eq]
  have same := t.nodup he
  subst j
  exact ⟨rfl,opposite_injective (t.independent i) eq⟩

theorem outside_trace (i : Fin T) (a : Fin 4) (j : Fin F × Bool)
    (hj : t.vertices i a ∉ Q.triangle diag j) :
    Tet (t.vertices i) ∩ Q.triangle diag j ⊆ opposite (t.vertices i) a := by
  have cv : Convex ℝ (Tet (t.vertices i) ∩ Q.triangle diag j) :=
    (convex_convexHull ℝ _).inter (halfQuad_convex _ _ _)
  rw [PyramidFaces.generated_by_vertices cv (t.trace i j)]
  apply convexHull_mono
  rintro _ ⟨⟨b,rfl⟩,_,hb⟩
  exact ⟨b,⟨mem_univ _,fun eq => hj (eq ▸ hb)⟩,rfl⟩

/-- At an interior point of K, the star can end only on a tetrahedron
    missing v. The union of all such tetrahedra is closed by finiteness. -/
theorem interior_contact (hx : x ∈ frontier (t.star v)) (inside : x ∈ interior K) :
    ∃ j, v ∉ Tet (t.vertices j) ∧ x ∈ Tet (t.vertices j) := by
  let I := {j : Fin T // v ∉ Tet (t.vertices j)}
  let R := ⋃ j : I, Tet (t.vertices j.val)
  have cl : IsClosed R := isClosed_iUnion_of_finite (fun j : I =>
    (finite_range (t.vertices j.val)).isClosed_convexHull)
  have sub : interior K ∩ Rᶜ ⊆ t.star v := by
    rintro y ⟨hy,miss⟩
    obtain ⟨j,hj⟩ := (t.cover y).mp (interior_subset hy)
    refine ⟨j,?_,hj⟩
    by_contra outside
    exact miss (mem_iUnion.mpr ⟨⟨j,outside⟩,hj⟩)
  have hit : x ∈ R := by
    by_contra miss
    exact hx.2 (interior_maximal sub (isOpen_interior.inter cl.isOpen_compl) ⟨inside,miss⟩)
  obtain ⟨j,hj⟩ := mem_iUnion.mp hit
  exact ⟨j.val,j.property,hj⟩

/-- This equality allows points on the seam to occur on both sides. -/
theorem star_surface (hv : v ∈ t.Extra) (x : X) :
    x ∈ frontier (t.star v) ↔
      (∃ i a, t.vertices i a = v ∧ x ∈ opposite (t.vertices i) a) ∨ x ∈ t.disk v := by
  constructor
  · intro hx
    have starX := (t.star_compact v).isClosed.frontier_subset hx
    by_cases inside : x ∈ interior K
    · obtain ⟨j,hj,hit⟩ := t.interior_contact hx inside
      exact Or.inl (t.outside_link hv j hj ⟨starX,hit⟩)
    · have front : x ∈ frontier K := ⟨subset_closure (t.star_subset v starX),inside⟩
      obtain ⟨j,hj⟩ := (Q.triangle_skin diag x).mp front
      by_cases through : v ∈ Q.triangle diag j
      · exact Or.inr ⟨starX,j,through,hj⟩
      · obtain ⟨i,hi,hit⟩ := starX
        obtain ⟨a,apex⟩ := t.vertex_transfer hv i hi
        exact Or.inl ⟨i,a,apex,t.outside_trace i a j (apex.symm ▸ through) ⟨hit,hj⟩⟩
  · rintro (⟨i,a,apex,hit⟩|hd)
    · exact apex ▸ t.opposite_frontier i a hit
    · exact t.disk_frontier v hd

#print axioms disk_subset
#print axioms disk_skin
#print axioms disk_frontier
#print axioms opposite_last
#print axioms opposite_frontier
#print axioms tet_of_opposite
#print axioms opposite_nodup
#print axioms outside_trace
#print axioms interior_contact
#print axioms star_surface

end PolyHex.Prescribed.Refined
