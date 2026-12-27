import ChannelMesh

/-!
# The closed regions left after installing the channels

The index set keeps one remainder per parent, possibly empty, and one
entry for every installed hexahedron. The regions cover the whole
domain. No region contains an interior point of a different region.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)

abbrev Region := p.Part R.split ⊕ N.Index

def region : N.Region → Set X :=
  Sum.elim (fun u => (N.batch u).rest) (fun i => (N.solid i).cell.body)

theorem regions_cover (x : X) : x ∈ K ↔ ∃ s, x ∈ N.region s := by
  constructor
  · intro hx
    rcases N.cover.subset hx with installed|remaining
    · obtain ⟨i,hi⟩ := (N.support_iff x).mp installed
      exact ⟨.inr i,hi⟩
    · obtain ⟨u,hu⟩ := mem_iUnion.mp remaining
      exact ⟨.inl u,hu⟩
  · rintro ⟨u|i,h⟩
    · exact p.piece_in R.split u ((N.batch u).rest_sub h)
    · exact p.piece_in R.split i.1 (N.inside i h)

theorem region_private (s : N.Region) (x : X) (hx : x ∈ interior (N.region s))
    (t : N.Region) (ht : x ∈ N.region t) : t = s := by
  rcases s with u|i <;> rcases t with v|j
  · exact congrArg Sum.inl (p.piece_private R.split u x
      (interior_mono (N.batch u).rest_sub hx) v ((N.batch v).rest_sub ht))
  · obtain ⟨inside,miss⟩ := (N.batch u).rest_interior.subset hx
    have eq := p.piece_private R.split u x inside j.1 (N.inside j ht)
    subst u
    exact (miss ((N.batch j.1).cell_sub j.2 ht)).elim
  · have eq := p.piece_private R.split i.1 x (interior_mono (N.inside i) hx)
      v ((N.batch v).rest_sub ht)
    subst v
    exact (disjoint_left.mp (N.batch i.1).rest_misses ht
      (interior_mono ((N.batch i.1).cell_sub i.2) hx)).elim
  · exact congrArg Sum.inr (FacetGeometry.interior_private (i := i) (j := j) N.regular hx ht).symm

theorem region_count : Nat.card N.Region = Nat.card (p.Part R.split) + Nat.card N.Index :=
  Nat.card_sum

theorem region_compact (s : N.Region) : IsCompact (N.region s) := by
  rcases s with u|i
  · exact (N.batch u).rest_compact
  · exact Projection.cell_compact (N.solid i).cell

theorem region_regular (s : N.Region) : closure (interior (N.region s)) = N.region s := by
  rcases s with u|i
  · exact (N.batch u).rest_regular
  · exact Residue.regular_convex (N.solid i).cell.closed (N.solid i).cell.convex (N.solid i).full

#print axioms Region
#print axioms region
#print axioms regions_cover
#print axioms region_private
#print axioms region_count
#print axioms region_compact
#print axioms region_regular

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
