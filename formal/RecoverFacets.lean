import Refinement
import FlagContact

/-! Exact recovery of the prescribed boundary from a refinement
    with no extra vertices in the prescribed triangles. -/

namespace PolyHex.Prescribed.Refined

open Set Cubical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

private theorem vertex_count {n : ℕ} {v : Fin n → X} (hi : AffineIndependent ℝ v) :
    (range v).ncard = n := by
  rw [← image_univ, ncard_image_of_injective _ hi.injective, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem opposite_count {v : Fin 4 → X} (hi : AffineIndependent ℝ v) (k : Fin 4) :
    (v '' (univ \ {k})).ncard = 3 := by
  rw [ncard_image_of_injective _ hi.injective, ncard_diff_singleton_of_mem (mem_univ k),
    ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Three distinct vertices of a tetrahedron determine a facet.
    The fourth vertex is missing by cardinality. -/
private theorem three_vertices {v : Fin 4 → X} (hi : AffineIndependent ℝ v)
    {w : Fin 3 → X} (ind : AffineIndependent ℝ w) (sub : range w ⊆ range v) :
    Facet (Tet v) (convexHull ℝ (range w)) := by
  have miss : ¬ range v ⊆ range w := by
    intro incl
    have n := ncard_le_ncard incl (finite_range _)
    rw [vertex_count hi, vertex_count ind] at n
    exact (by decide : ¬4 ≤ 3) n
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := not_subset.mp miss
  have incl : range w ⊆ v '' (univ \ {k}) := by
    intro x hx
    obtain ⟨i,rfl⟩ := sub hx
    exact ⟨i,⟨mem_univ _, fun e => hk (e ▸ hx)⟩,rfl⟩
  have eq := eq_of_subset_of_ncard_le incl
    ((opposite_count hi k).trans (vertex_count ind).symm).le ((toFinite _).image v)
  rw [eq]
  exact opposite_facet hi k

variable (t : Refined Q diag T)

/-- A clean trace is also a face of the prescribed triangle. Indeed,
    its generating tetrahedral vertices are all corners of that triangle. -/
theorem trace_other (h : t.Clean) (i : Fin T) (j : Fin F × Bool) :
    IsExtreme ℝ (Q.triangle diag j) (Q.triangle diag j ∩ Tet (t.vertices i)) := by
  let w := halfTriple (Q.quad j.1) (diag j.1) j.2
  have hull : convexHull ℝ (range w) = Q.triangle diag j := half_hull _ _ _
  have cv : Convex ℝ (Q.triangle diag j) := hull ▸ convex_convexHull ℝ (range w)
  have tc : Convex ℝ (Tet (t.vertices i)) := convex_convexHull ℝ _
  have gen := PyramidFaces.generated_by_vertices (tc.inter cv) (t.trace i j)
  have sub : range (t.vertices i) ∩ (Tet (t.vertices i) ∩ Q.triangle diag j) ⊆ range w := by
    rintro _ ⟨⟨a,rfl⟩,_,hit⟩
    exact h i a j hit
  have ind : AffineIndependent ℝ w := half_independent _ _ _
  have ex := FlagContact.vertex_face ind sub
  rw [← gen, hull] at ex
  rw [inter_comm]
  exact ex

/-- One tetrahedron containing the center of the triangle must contain
    the entire triangle. Extremality on the tetrahedral side then identifies
    the three corners as tetrahedral vertices. -/
theorem triangle_facet (d : Domain K) (h : t.Clean) (j : Fin F × Bool) :
    ∃ i, Facet (Tet (t.vertices i)) (Q.triangle diag j) := by
  let w := halfTriple (Q.quad j.1) (diag j.1) j.2
  have ind : AffineIndependent ℝ w := half_independent _ _ _
  have hull : convexHull ℝ (range w) = Q.triangle diag j := half_hull _ _ _
  have rad := Center.radial (finite_range w) (range_nonempty w)
  rw [hull] at rad
  have hit : Center.mean (range w) ∈ Q.triangle diag j := rad.member
  rw [t.traces_cover d.compact.isClosed j, mem_iUnion] at hit
  obtain ⟨i,hi,_⟩ := hit
  have sub := FlagContact.center_forces rad (t.trace_other h i j) hi
  have ex := t.trace i j
  rw [inter_eq_self_of_subset_right sub, ← hull] at ex
  have corners := ex.extremePoints_subset_extremePoints
  rw [FlagContact.simplex_vertices ind] at corners
  refine ⟨i,?_⟩
  rw [← hull]
  exact three_vertices (t.independent i) ind (corners.trans extremePoints_convexHull_subset)

/-- Conversely, if a tetrahedral facet lies on the frontier, the
    prescribed triangle through its center contains that facet. Cleanliness
    sends its three distinct vertices to the three prescribed corners. -/
theorem triangle_of_facet (h : t.Clean) (i : Fin T) {S : Set X}
    (hs : Facet (Tet (t.vertices i)) S) (front : S ⊆ frontier K) :
    ∃ j, S = Q.triangle diag j := by
  obtain ⟨k,eq,_⟩ := (tet_facet_iff (t.independent i) S).mp hs
  let V := t.vertices i '' (univ \ {k})
  have gen : convexHull ℝ V = S := eq
  have size : V.ncard = 3 := opposite_count (t.independent i) k
  have fin : V.Finite := (toFinite _).image _
  have ne : V.Nonempty := (ncard_pos fin).mp (by rw [size]; decide)
  have rad := Center.radial fin ne
  rw [gen] at rad
  obtain ⟨j,hit⟩ := (Q.triangle_skin diag _).mp (front rad.member)
  have sub := FlagContact.center_forces rad
    (FlagContact.contact_down (t.trace i j) hs.1.2.2.2 IsExtreme.rfl) hit
  let w := halfTriple (Q.quad j.1) (diag j.1) j.2
  have ind : AffineIndependent ℝ w := half_independent _ _ _
  have incl : V ⊆ range w := by
    rintro _ ⟨a,ha,rfl⟩
    apply h i a j
    apply sub
    rw [← gen]
    exact subset_convexHull ℝ V ⟨a,ha,rfl⟩
  have same := eq_of_subset_of_ncard_le incl
    ((vertex_count ind).trans size.symm).le (finite_range _)
  refine ⟨j,?_⟩
  rw [← gen, same]
  exact half_hull _ _ _

theorem skin_of_clean (d : Domain K) (h : t.Clean) (S : Set X) :
    ((∃ i, Facet (Tet (t.vertices i)) S) ∧ S ⊆ frontier K) ↔
      ∃ f b, S = halfQuad (Q.quad f) (diag f) b := by
  constructor
  · rintro ⟨⟨i,hs⟩,front⟩
    obtain ⟨⟨f,b⟩,eq⟩ := t.triangle_of_facet h i hs front
    exact ⟨f,b,eq⟩
  · rintro ⟨f,b,rfl⟩
    exact ⟨t.triangle_facet d h (f,b),
      fun x hx => (Q.triangle_skin diag x).mpr ⟨(f,b),hx⟩⟩

/-- All tetrahedra and their indexing are unchanged. -/
def compatible (d : Domain K) (h : t.Clean) : Compatible Q diag T where
  vertices := t.vertices
  independent := t.independent
  nodup := t.nodup
  cover := t.cover
  contact := t.contact
  skin := t.skin_of_clean d h

theorem compatible_rational_iff (d : Domain K) (h : t.Clean) :
    (t.compatible d h).Rational ↔ t.Rational := Iff.rfl

#print axioms trace_other
#print axioms triangle_facet
#print axioms triangle_of_facet
#print axioms skin_of_clean
#print axioms compatible
#print axioms compatible_rational_iff

end PolyHex.Prescribed.Refined
