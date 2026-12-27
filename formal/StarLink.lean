import Refinement
import Mathlib.Analysis.Convex.Topology

/-!
# Closed stars and their opposite faces in a refined tetrahedralization

A vertex of one tetrahedron is a vertex of every tetrahedron containing it.
Consequently a contact with a tetrahedron missing the vertex lies in the
opposite facet of each incident tetrahedron involved in that contact.
-/

namespace PolyHex.Prescribed.Refined
open Set Cubical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T) {v x : X}

/-- The closed star is the union of all closed tetrahedra through v. -/
def star (v : X) : Set X :=
  {x | ∃ i, v ∈ Tet (t.vertices i) ∧ x ∈ Tet (t.vertices i)}

theorem star_compact (v : X) : IsCompact (t.star v) := by
  let I := {i : Fin T // v ∈ Tet (t.vertices i)}
  have eq : t.star v = ⋃ i : I, Tet (t.vertices i.val) := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨i,hi,hx⟩ => ⟨⟨i,hi⟩,hx⟩, fun ⟨i,hx⟩ => ⟨i.val,i.property,hx⟩⟩
  rw [eq]
  exact isCompact_iUnion (fun i => (finite_range (t.vertices i.val)).isCompact_convexHull)

theorem star_subset (v : X) : t.star v ⊆ K := by
  rintro x ⟨i,_,hx⟩
  exact (t.cover x).mpr ⟨i,hx⟩

theorem mem_star (hv : v ∈ t.Extra) : v ∈ t.star v := by
  obtain ⟨i,a,rfl,_⟩ := hv
  have h : t.vertices i a ∈ Tet (t.vertices i) := subset_convexHull ℝ _ (mem_range_self a)
  exact ⟨i,h,h⟩

theorem star_nonempty (hv : v ∈ t.Extra) : (t.star v).Nonempty :=
  ⟨v,t.mem_star hv⟩

theorem star_segment (hx : x ∈ t.star v) : segment ℝ v x ⊆ t.star v := by
  obtain ⟨i,hi,hx⟩ := hx
  exact fun _ h => ⟨i,hi,(convex_convexHull ℝ _).segment_subset hi hx h⟩

/-- A face of one tetrahedron contained in another remains a face there. -/
theorem transfer_face {i j : Fin T} {E : Set X}
    (ex : IsExtreme ℝ (Tet (t.vertices i)) E) (sub : E ⊆ Tet (t.vertices j)) :
    IsExtreme ℝ (Tet (t.vertices j)) E :=
  (t.contact j i).trans (ex.mono inter_subset_right (subset_inter sub ex.1))

theorem transfer_vertex {j : Fin T} (old : v ∈ range (t.vertices j))
    (i : Fin T) (hi : v ∈ Tet (t.vertices i)) : ∃ a, t.vertices i a = v := by
  have ex := PyramidFaces.subset_extreme (t.independent j) (singleton_subset_iff.mpr old)
  rw [convexHull_singleton] at ex
  have moved := t.transfer_face (i := j) (j := i) ex (singleton_subset_iff.mpr hi)
  change v ∈ range (t.vertices i)
  exact extremePoints_convexHull_subset (isExtreme_singleton.mp moved)

theorem vertex_transfer (hv : v ∈ t.Extra) (i : Fin T) (hi : v ∈ Tet (t.vertices i)) :
    ∃ a, t.vertices i a = v := by
  obtain ⟨j,a,he,_⟩ := hv
  exact t.transfer_vertex (j := j) ⟨a,he⟩ i hi

theorem link_facet (i : Fin T) (a : Fin 4) :
    Facet (Tet (t.vertices i)) (opposite (t.vertices i) a) :=
  opposite_facet (t.independent i) a

theorem link_subset_star (i : Fin T) (a : Fin 4) :
    opposite (t.vertices i) a ⊆ t.star (t.vertices i a) :=
  fun _ hx => ⟨i,subset_convexHull ℝ _ (mem_range_self a),(t.link_facet i a).1.2.2.2.1 hx⟩

/-- The entire contact, including any edge or isolated vertex, is contained
    in the opposite facet if the other tetrahedron misses the apex. -/
theorem outside_opposite (i : Fin T) (a : Fin 4) (j : Fin T)
    (hj : t.vertices i a ∉ Tet (t.vertices j)) :
    Tet (t.vertices i) ∩ Tet (t.vertices j) ⊆ opposite (t.vertices i) a := by
  have cv : Convex ℝ (Tet (t.vertices i) ∩ Tet (t.vertices j)) :=
    (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
  rw [PyramidFaces.generated_by_vertices cv (t.contact i j)]
  apply convexHull_mono
  rintro _ ⟨⟨b,rfl⟩,_,h⟩
  exact ⟨b,⟨mem_univ _,fun eq => hj (eq ▸ h)⟩,rfl⟩

theorem outside_link (hv : v ∈ t.Extra) (j : Fin T) (hj : v ∉ Tet (t.vertices j))
    {x : X} (hx : x ∈ t.star v ∩ Tet (t.vertices j)) :
    ∃ i a, t.vertices i a = v ∧ x ∈ opposite (t.vertices i) a := by
  obtain ⟨⟨i,hi,hx⟩,hjx⟩ := hx
  obtain ⟨a,he⟩ := t.vertex_transfer hv i hi
  exact ⟨i,a,he,t.outside_opposite i a j (he.symm ▸ hj) ⟨hx,hjx⟩⟩

#print axioms star_compact
#print axioms star_subset
#print axioms mem_star
#print axioms star_nonempty
#print axioms star_segment
#print axioms transfer_face
#print axioms transfer_vertex
#print axioms vertex_transfer
#print axioms link_facet
#print axioms link_subset_star
#print axioms outside_opposite
#print axioms outside_link

end PolyHex.Prescribed.Refined
