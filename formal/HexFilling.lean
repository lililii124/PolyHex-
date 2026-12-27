import RegionRefinement

/-!
# A local filling indexed by its actual solids

The interface predicate includes faces of every dimension. It is invariant
under reindexing the cells of a local mesh.
-/
namespace PolyHex.Prescribed
open Set Cubical
noncomputable section
structure HexFilling (K : Set X) (I : Type) where
  block : I → SolidHex
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ (block i).cell.body
  meet : ∀ i j, IsExtreme ℝ (block i).cell.body ((block i).cell.body ∩ (block j).cell.body)
  distinct : Function.Injective (fun i => (block i).cell.body)

namespace HexFilling
variable {K : Set X} {I J : Type} (L : HexFilling K I)

abbrev body (i) := (L.block i).cell.body
def mesh : Mesh K I := ⟨fun i => (L.block i).cell,L.cover,L.meet⟩
theorem regular : FacetGeometry.Regular L.mesh := ⟨fun i => (L.block i).full,L.distinct⟩

def Rational : Prop := ∀ i u, RationalPoint ((L.block i).cell.corner u)
def HasFace (S : Set X) : Prop := ∃ i, Assembly.Face (L.body i) S
def HasFacet (S : Set X) : Prop := ∃ i, Facet (L.body i) S
theorem subset (i) : L.body i ⊆ K := L.mesh.subset i

theorem face_of_facet {S} (h : L.HasFacet S) : L.HasFace S := by
  obtain ⟨i,f⟩ := h
  obtain ⟨r,rfl⟩ := ((L.block i).listed _).mp f
  exact ⟨i,(finite_range _).isCompact_convexHull.isClosed,f.1.2.2.1,f.1.2.2.2⟩

theorem face_of_face {S T} (h : L.HasFace S) (h' : Assembly.Face S T) : L.HasFace T := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i,hi.trans h'⟩

theorem facet_eq_of_center {g : Quad} {i} (f : Facet (L.body i) g.body)
    {z} (a : z ∈ openSegment ℝ (g.v 0) (g.v 2)) (b : z ∈ openSegment ℝ (g.v 1) (g.v 3))
    {S} (s : L.HasFacet S) (hit : z ∈ S) : g.body = S := by
  obtain ⟨j,h⟩ := s
  obtain ⟨r,rfl⟩ := ((L.block j).listed _).mp h
  have sub := FacetGeometry.center_hit (m:=L.mesh) (i:=i) f a b (j:=j) (h.1.2.2.2.1 hit)
  have tr := L.mesh.transfer (i:=i) (j:=j) f.1.2.2.2 sub
  have ex := (tr.inter h.1.2.2.2).mono sub inter_subset_left
  have gz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  have inc := (g.center_forces ex (g.convex.inter h.1.2.2.1) ⟨gz,hit⟩ a b).trans inter_subset_right
  exact Quad.rigid (tr.mono h.1.2.2.2.1 inc)

theorem exact_boundary {α : Type} {S : α → Set X}
    (facets : ∀ i, L.HasFacet (S i))
    (skin : ∀ x, x ∈ frontier K ↔ ∃ i, x ∈ S i) (A : Set X) :
    (L.HasFacet A ∧ A ⊆ frontier K) ↔ ∃ i, A = S i := by
  constructor
  · rintro ⟨⟨i,h⟩,bd⟩
    obtain ⟨r,rfl⟩ := ((L.block i).listed _).mp h
    let g := (L.block i).face r
    obtain ⟨z,a,b⟩ := g.diagonals
    obtain ⟨j,hj⟩ := (skin z).mp
      (bd (g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a))
    exact ⟨j,L.facet_eq_of_center h a b (facets j) hj⟩
  · rintro ⟨i,rfl⟩
    exact ⟨facets i,fun x hx => (skin x).mpr ⟨i,hx⟩⟩

theorem outer_unique {i j} {S} (f : Facet (L.body i) S) (b : S ⊆ frontier K)
    (sub : S ⊆ L.body j) : i = j := by
  obtain ⟨r,rfl⟩ := ((L.block i).listed _).mp f
  let g := (L.block i).face r
  obtain ⟨z,a,d⟩ := g.diagonals
  have gz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  obtain ⟨_,nz,_,pos,neg⟩ := QuadWedge.wedge g z a d
  by_contra ne
  exact (b gz).2 (FacetGeometry.shared_inside (i:=i) (j:=j) L.regular nz pos neg gz
    f.1.2.2.2.1 sub ne)

def reindex (e : J ≃ I) : HexFilling K J where
  block j := L.block (e j)
  cover x := (L.cover x).trans (e.surjective.exists)
  meet i j := L.meet (e i) (e j)
  distinct := L.distinct.comp e.injective

theorem reindex_face (e : J ≃ I) (S) : (L.reindex e).HasFace S ↔ L.HasFace S := by
  symm
  exact e.surjective.exists

theorem reindex_facet (e : J ≃ I) (S) : (L.reindex e).HasFacet S ↔ L.HasFacet S := by
  symm
  exact e.surjective.exists

theorem reindex_rat (e : J ≃ I) : (L.reindex e).Rational ↔ L.Rational := by
  symm
  exact e.surjective.forall

#print axioms regular
#print axioms face_of_facet
#print axioms face_of_face
#print axioms facet_eq_of_center
#print axioms exact_boundary
#print axioms outer_unique
#print axioms reindex
#print axioms reindex_face
#print axioms reindex_facet
#print axioms reindex_rat
end HexFilling
end
end PolyHex.Prescribed
