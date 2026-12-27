import BoundaryFiniteMesh

/-!
# Consequences of the unnumbered mesh specification

Every convex cell is full-dimensional and each of its facets satisfies
the planar supporting-line test. The boundary contains exactly the input
vertices and whole edges. In particular an input seam has no added vertex.
-/
namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {F q : ℕ} {Q : Grid K F q}

theorem Lists.joins (h : Lists Q B) (x y : X) :
    Edge B {x,y} ↔ ∃ j, TriangleSystem.Joins (Q.edges j) x y := by
  rw [h.edges]
  constructor
  · intro edge
    obtain ⟨i,_,eq⟩ := Finset.mem_map.mp edge
    change ({(Q.edges i).1,(Q.edges i).2} : Set X) = {x,y} at eq
    obtain ⟨_,ne,_⟩ := Q.side i
    refine ⟨i,segment_joins ne ?_⟩
    rw [← convexHull_pair,← convexHull_pair,eq]
  · rintro ⟨j,hit⟩
    refine Finset.mem_map.mpr ⟨j,Finset.mem_univ _,?_⟩
    change ({(Q.edges j).1,(Q.edges j).2} : Set X) = {x,y}
    rcases hit with e|e
    · rw [e]
    · rw [e]
      exact pair_comm _ _

namespace Mesh
variable (m : Mesh K B C)
include m

theorem full {A} (a : A ∈ C) : (interior A).Nonempty := by
  obtain ⟨c,rfl⟩ := (hexCell_iff_unitCube A).mpr
    ⟨m.compact _ a,m.convex _ a,m.cube _ a⟩
  exact c.interior_nonempty

theorem planar_facets {A S} (a : A ∈ C) (face : Facet A S) :
    ∃ v : Tuple, StrictPlanar v ∧ S = body v := by
  obtain ⟨c,rfl⟩ := (hexCell_iff_unitCube A).mpr
    ⟨m.compact _ a,m.convex _ a,m.cube _ a⟩
  obtain ⟨i,eq⟩ := (c.facet_iff S).mp face
  obtain ⟨P⟩ := c.exists_planes
  exact ⟨_,(P.quad i).strictPlanar,eq.symm⟩

theorem closed_contact {A D} (a : A ∈ C) (b : D ∈ C) :
    Assembly.Face A (A ∩ D) ∧ Assembly.Face D (A ∩ D) := by
  have closed := (m.compact _ a).isClosed.inter (m.compact _ b).isClosed
  have convex := (m.convex _ a).inter (m.convex _ b)
  exact ⟨⟨closed,convex,m.meet _ a _ b⟩,
    ⟨closed,convex,by rw [inter_comm]; exact m.meet _ b _ a⟩⟩

theorem exact_vertices (s : Surface K B) (x : X) :
    (x ∈ frontier K ∧ ∃ A ∈ C, x ∈ A.extremePoints ℝ) ↔ ∃ v ∈ B, x ∈ range v := by
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨L,_,onto⟩ := h.index m
  have vertices : (∃ A ∈ C, x ∈ A.extremePoints ℝ) ↔
      ∃ i, x ∈ (L.body i).extremePoints ℝ := by
    constructor
    · rintro ⟨A,ha,hx⟩
      obtain ⟨i,rfl⟩ := (onto A).mp ha
      exact ⟨i,hx⟩
    · rintro ⟨i,hx⟩
      exact ⟨_,(onto _).mpr ⟨i,rfl⟩,hx⟩
  rw [vertices,L.exact_vertices]
  constructor
  · rintro ⟨i,hx⟩
    exact ⟨_,h.all i,hx⟩
  · rintro ⟨v,hv,hx⟩
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact ⟨i,hx⟩

theorem exact_edges (s : Surface K B) (x y : X) :
    ((x ≠ y ∧ ∃ A ∈ C, IsExtreme ℝ A (segment ℝ x y)) ∧ segment ℝ x y ⊆ frontier K) ↔
      Edge B {x,y} := by
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨L,_,onto⟩ := h.index m
  rw [h.joins,← L.exact_edges]
  refine and_congr_left' (and_congr_right' ?_)
  constructor
  · rintro ⟨A,ha,ex⟩
    obtain ⟨i,rfl⟩ := (onto A).mp ha
    exact ⟨i,ex⟩
  · rintro ⟨i,ex⟩
    exact ⟨_,(onto _).mpr ⟨i,rfl⟩,ex⟩

theorem intact (s : Surface K B) {x y z : X} (edge : Edge B {x,y})
    (hit : z ∈ openSegment ℝ x y) {A} (a : A ∈ C) : z ∉ A.extremePoints ℝ := by
  obtain ⟨q,Q,h⟩ := s.grid
  obtain ⟨L,_,onto⟩ := h.index m
  obtain ⟨i,rfl⟩ := (onto A).mp a
  obtain ⟨j,ends⟩ := (h.joins x y).mp edge
  apply L.intact j _ i
  rcases ends with eq|eq
  · rw [eq]
    exact hit
  · rw [eq,openSegment_symm]
    exact hit

#print axioms full
#print axioms planar_facets
#print axioms closed_contact
#print axioms exact_vertices
#print axioms exact_edges
#print axioms intact
end Mesh
#print axioms Lists.joins
end PolyHex.Prescribed.Unnumbered
