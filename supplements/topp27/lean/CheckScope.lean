import BoundaryJoint

/-!
# Scope checks for the prescribed-boundary theorem

This client of the proof library takes only a domain and a boundary
quadrangulation. The first conclusion provides a comparison triangulation
for every diagonal assignment before any parity conditions are used.
The final theorem spells out the geometric conclusions for a single mesh.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads

variable {K : Set X} {B : Finset Tuple}

theorem every_diagonal (d : Domain K) (s : Surface K B) (δ : Tuple → Bool) :
    ∃ T, Triangulation K B δ T := by
  obtain ⟨_,Q,h⟩ := s.grid
  obtain ⟨_,t,_⟩ := fixed_boundary d Q (fun i => δ (Q.quad i).v)
  obtain ⟨δ',T,u,_,agree⟩ := h.triangulation t
  refine ⟨T,u.full,u.distinct,u.cover,u.meet,?_⟩
  intro S
  rw [u.skin]
  have same (v : Tuple) (hv : v ∈ B) : δ' v = δ v := by
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact agree i
  constructor
  · rintro ⟨v,hv,b,rfl⟩
    exact ⟨v,hv,b,by rw [same v hv]⟩
  · rintro ⟨v,hv,b,rfl⟩
    exact ⟨v,hv,b,by rw [same v hv]⟩

theorem interior_avoids_other_cell (s : Surface K B)
    {C : Finset (Set X)} (m : Mesh K B C) {A D} (a : A ∈ C) (b : D ∈ C) (ne : A ≠ D) :
    Disjoint (interior A) D := by
  obtain ⟨_,_,h⟩ := s.grid
  obtain ⟨L,_,onto⟩ := h.index m
  obtain ⟨i,rfl⟩ := (onto _).mp a
  obtain ⟨j,rfl⟩ := (onto _).mp b
  exact L.disjoint_of_ne (fun e => ne (congrArg L.body e))

/-- No triangulation, visibility kernel, boundary connectivity, genus or
global coloring is supplied. The last universal quantifier compares sizes.
All tests on the frontier include coplanar seams. -/
theorem explicit_geometry (d : Domain K) (s : Surface K B) :
    (∃ C : Finset (Set X),
      (K = ⋃ A ∈ C, A) ∧
      (∀ A ∈ C, IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
        Nonempty (FacePoset A ≃o FacePoset CubeExample.cube)) ∧
      (∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint (interior A) D) ∧
      (∀ A ∈ C, ∀ D ∈ C, Assembly.Face A (A ∩ D) ∧ Assembly.Face D (A ∩ D)) ∧
      (∀ A ∈ C, ∀ S, Facet A S → ∃ v : Tuple, StrictPlanar v ∧ S = body v) ∧
      (∀ S, ((∃ A ∈ C, Facet A S) ∧ S ⊆ frontier K) ↔ ∃ v ∈ B, S = body v) ∧
      (∀ x y, ((x ≠ y ∧ ∃ A ∈ C, IsExtreme ℝ A (segment ℝ x y)) ∧
        segment ℝ x y ⊆ frontier K) ↔ Edge B {x,y}) ∧
      (∀ x, (x ∈ frontier K ∧ ∃ A ∈ C, x ∈ A.extremePoints ℝ) ↔ ∃ v ∈ B, x ∈ range v) ∧
      (∀ x y z, Edge B {x,y} → z ∈ openSegment ℝ x y →
        ∀ A ∈ C, z ∉ A.extremePoints ℝ) ∧
      (RationalSurface B → RationalMesh C) ∧
      (∀ δ T, Triangulation K B δ T → C.card ≤ 385568 * T.card)) ↔
    B.card % 2 = 0 ∧ ∀ E : Finset (Set X), (∀ e ∈ E, Edge B e) →
      Unordered.EvenDegrees E → Unordered.Bounds K E → E.card % 2 = 0 := by
  obtain ⟨_,Q,_⟩ := s.grid
  have k := (domain_iff Q).mp d
  change _ ↔ Cycles K B
  constructor
  · rintro ⟨C,cover,cell,_,contacts,_,skin,_,_,_,_,_⟩
    refine (exists_iff k s).mp ⟨C,fun A a => (cell A a).1,fun A a => (cell A a).2.1,
      fun A a => (cell A a).2.2.2,?_,fun A a D b => (contacts A a D b).1.extreme,skin⟩
    intro x
    rw [cover]
    simp only [mem_iUnion,exists_prop]
  · intro parity
    obtain ⟨C,m,rat,bound⟩ := (simultaneous k s).mpr parity
    refine ⟨C,?_,fun A a => ⟨m.compact A a,m.convex A a,m.full a,m.cube A a⟩,
      fun _ a _ b ne => interior_avoids_other_cell s m a b ne,
      fun _ a _ b => m.closed_contact a b,fun _ a _ f => m.planar_facets a f,
      m.skin,m.exact_edges s,m.exact_vertices s,
      fun _ _ _ edge hit _ a => m.intact s edge hit a,rat,bound⟩
    ext x
    simp only [m.cover,mem_iUnion,exists_prop]

#print axioms every_diagonal
#print axioms interior_avoids_other_cell
#print axioms explicit_geometry
end PolyHex.Prescribed.Unnumbered
