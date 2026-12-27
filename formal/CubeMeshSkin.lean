import CubeMeshIff

/-!
# Geometric boundary and interior consequences of a cubical mesh

The boundary-facet condition determines every boundary vertex and
every boundary edge. The intersection rule also excludes any contact
between a cell interior and another cell, including its boundary.
-/
namespace PolyHex.Prescribed.LatticeMesh
open Cubical Set
variable {K : Set X} {F q H : ℕ} {Q : Grid K F q} (L : LatticeMesh Q H)

include L in
theorem compact_union : IsCompact K := by
  have eq : K = ⋃ i, L.body i := by ext x; rw [L.cover,mem_iUnion]
  rw [eq]
  exact isCompact_iUnion L.compact

theorem full (i : Fin H) : (interior (L.body i)).Nonempty := by
  obtain ⟨G,same⟩ := L.geometric
  rw [← same]
  exact G.regular.full i

theorem disjoint_of_ne {i j : Fin H} (ne : i ≠ j) :
    Disjoint (interior (L.body i)) (L.body j) := by
  obtain ⟨G,same⟩ := L.geometric
  rw [← same,← same]
  exact disjoint_left.mpr (fun _ hi hj => ne (FacetGeometry.interior_private G.regular hi hj))

theorem exact_vertices (x : X) :
    (x ∈ frontier K ∧ ∃ i, x ∈ (L.body i).extremePoints ℝ) ↔
      ∃ f, x ∈ range (Q.quad f).v := by
  obtain ⟨G,same⟩ := L.geometric
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  simp only [← same,HexCell.vertices]
  exact (G.withTable t).exact_vertices x

/-- A genuine one-dimensional face of a cell. -/
def Edge (x y : X) : Prop :=
  x ≠ y ∧ ∃ i, IsExtreme ℝ (L.body i) (segment ℝ x y)

theorem edge_iff (m : Mesh K (Fin H)) (same : ∀ i, (m.cell i).body = L.body i)
    (x y : X) : L.Edge x y ↔ m.Edge x y := by
  constructor
  · rintro ⟨ne,i,ex⟩
    rw [← same] at ex
    exact ⟨i,(Cubical.edge_iff _ _ _).mpr ⟨ne,ex⟩⟩
  · rintro ⟨i,h⟩
    obtain ⟨ne,ex⟩ := (Cubical.edge_iff (m.cell i) x y).mp h
    rw [same] at ex
    exact ⟨ne,i,ex⟩

theorem exact_edges (x y : X) :
    (L.Edge x y ∧ segment ℝ x y ⊆ frontier K) ↔
      ∃ j, TriangleSystem.Joins (Q.edges j) x y := by
  obtain ⟨G,same⟩ := L.geometric
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  rw [L.edge_iff G.mesh same]
  exact (G.withTable t).exact_edges L.compact_union x y

theorem intact (j : Fin q) {z : X} (hz : z ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2)
    (i : Fin H) : z ∉ (L.body i).extremePoints ℝ := by
  obtain ⟨G,same⟩ := L.geometric
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  rw [← same,HexCell.vertices]
  exact (G.withTable t).intact j hz i

include L in
theorem necessary : Conditions Q := by
  obtain ⟨M,_⟩ := L.complete
  exact M.necessary L.compact_union

#print axioms compact_union
#print axioms full
#print axioms disjoint_of_ne
#print axioms exact_vertices
#print axioms Edge
#print axioms edge_iff
#print axioms exact_edges
#print axioms intact
#print axioms necessary
end PolyHex.Prescribed.LatticeMesh
