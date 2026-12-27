import HexFilling
import Rational

/-!
# Sending a complete local filling through one positive projective chart

The target region is specified explicitly. An equality of images
suffices to change coordinates, including the supported faces.
-/
namespace PolyHex.Prescribed.HexFilling
open Set Projection
noncomputable section
variable {K B : Set X} {I : Type} (L : HexFilling K I)

theorem body_compact (i) : IsCompact (L.body i) := by
  rw [body,Cubical.HexCell.hull]
  exact (finite_range _).isCompact_convexHull

include L in
theorem compact [Finite I] : IsCompact K := by
  have eq : K = ⋃ i, L.body i := by
    ext x
    rw [L.cover,mem_iUnion]
  rw [eq]
  exact isCompact_iUnion L.body_compact

variable (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap K)
  (onto : F e.toLinearMap '' K = B)

include hp in
theorem block_pos (i) : PositiveOn e.toLinearMap (L.body i) :=
  fun _ h => hp (L.subset i h)

def map : HexFilling B I where
  block i := (L.block i).map e (L.block_pos e hp i)
  cover := by
    intro y
    rw [← onto]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := (L.cover x).mp hx
      exact ⟨i,x,hi,rfl⟩
    · rintro ⟨i,x,hx,rfl⟩
      exact ⟨x,L.subset i hx,rfl⟩
  meet := by
    intro i j
    have inj := injOn_of_homogeneous e.injective hp
    rw [SolidHex.map_body,SolidHex.map_body,← Projection.image_inter inj (L.subset i) (L.subset j)]
    exact (image_isExtreme_iff (L.block_pos e hp i) (inj.mono (L.subset i))
      (L.block i).cell.convex inter_subset_left).mpr (L.meet i j)
  distinct := by
    intro i j h
    have inj := injOn_of_homogeneous e.injective hp
    exact L.distinct ((inj.image_eq_image_iff (L.subset i) (L.subset j)).mp h)

theorem map_body (i) : (L.map e hp onto).body i = F e.toLinearMap '' L.body i := rfl
theorem map_vertex (i u) :
    ((L.map e hp onto).block i).cell.corner u = F e.toLinearMap ((L.block i).cell.corner u) :=
  (L.block i).map_corner e (L.block_pos e hp i) u

theorem map_rat (rat : L.Rational) (mat : PolyHex.Rational.RationalMap e.toLinearMap) :
    (L.map e hp onto).Rational := by
  intro i u
  rw [L.map_vertex]
  exact (PolyHex.Rational.projective mat (rat i u)).2

theorem map_facet {S} (hs : L.HasFacet S) :
    (L.map e hp onto).HasFacet (F e.toLinearMap '' S) := by
  obtain ⟨i,hi⟩ := hs
  have pos := L.block_pos e hp i
  exact ⟨i,(image_facet_iff pos (injOn_of_homogeneous e.injective pos) (L.block i).cell.convex
    hi.1.2.2.2.1).mpr hi⟩

theorem map_face {S} (hs : L.HasFace S) :
    (L.map e hp onto).HasFace (F e.toLinearMap '' S) := by
  obtain ⟨i,hi⟩ := hs
  have pos := L.block_pos e hp i
  have sp : PositiveOn e.toLinearMap S := fun _ h => pos (hi.extreme.1 h)
  have co := (L.body_compact i).of_isClosed_subset hi.closed hi.extreme.1
  exact ⟨i,(co.image_of_continuousOn (continuousOn_F sp)).isClosed,image_convex sp hi.convex,
    (image_isExtreme_iff pos (injOn_of_homogeneous e.injective pos) (L.block i).cell.convex
    hi.extreme.1).mpr hi.extreme⟩

theorem map_outer [Finite I] {S} (hs : L.HasFacet S) (bd : S ⊆ frontier K) :
    (L.map e hp onto).HasFacet (F e.toLinearMap '' S) ∧ F e.toLinearMap '' S ⊆ frontier B := by
  refine ⟨L.map_facet e hp onto hs,?_⟩
  rw [← onto,← Projection.image_frontier e hp L.compact]
  exact image_mono bd

#print axioms body_compact
#print axioms compact
#print axioms block_pos
#print axioms map
#print axioms map_body
#print axioms map_vertex
#print axioms map_rat
#print axioms map_facet
#print axioms map_face
#print axioms map_outer
end
end PolyHex.Prescribed.HexFilling
