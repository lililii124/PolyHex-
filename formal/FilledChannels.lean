import SharedWeights
import ChannelComplete
import ResidueFill
import GlobalAlong

/-!
# Filling both sides of the channel interface

First refine the entire channel mesh, preserving both caps of every
frustum. Then fill the closed remainder with the very same physical
weight table. A lateral triangle supplies common closed facets through
each of its points, including its edges and vertices.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)
variable (Y : N.Index → Frustum) (fit : ∀ i, (Y i).Fits (N.solid i))

abbrev CellId := Σ _ : N.Index, Fin 332

def CarriesSides {I : Type} (L : HexFilling N.support I) : Prop :=
  ∀ i d j t, let v := (Y i).side d j t
    TileRule.Mixed (N.weight Y) L (v 0) (v 1) (v 2)

include fit in
theorem filled_channels :
    ∃ L : HexFilling N.support N.CellId,
      (∀ f, L.HasFacet (Q.quad f).body) ∧ N.CarriesSides Y L ∧
      ((∀ i, (Y i).Rational) → L.Rational) := by
  choose P caps sides rat using fun i => (fit i).filling
  refine ⟨N.channelFill P caps,N.channelFill_base P caps,?_,?_⟩
  · intro i d j t
    exact N.shared_side Y fit i d j t (LocalSplit.carried_mono (sides i d j t)
      (fun _ h => (N.channelFill_facet P caps).mpr ⟨i,h⟩))
  · exact fun hr => (N.channelFill_rat P caps).mpr (fun i => rat i (hr i))

abbrev closedRest := closure (interior K \ N.support)
variable {m : ℕ} (C : TetCover m N.closedRest)
  (E : Marking Q) (corr : X → Bool)
  (cols : ∀ i, Marking.Columns E corr (Y i).x (Y i).y)
  (lat : ∀ i : N.Index, (N.batch i.1).lateral i.2 =
    ⋃ d, ⋃ j, ⋃ t, Tri ((Y i).side d j t))
  (range_hit : ∀ i d j t, ∃ a, range ((Y i).side d j t) ⊆ range (C.v a))

include cols lat range_hit in
theorem common_closed {I J : Type} {L : HexFilling N.support I} {H : HexFilling N.closedRest J}
    (sides : N.CarriesSides Y L) (shows : C.Shows (N.weight Y) (E.zero corr) H) :
    LocalSplit.Common L H (N.support ∩ N.closedRest) := by
  rintro x ⟨hx,hr⟩
  obtain ⟨i,hi⟩ := (N.support_iff x).mp hx
  have h := (lat i).subset ((N.rest_lateral i).subset ⟨hr,hi⟩)
  simp only [mem_iUnion] at h
  obtain ⟨d,j,t,hx⟩ := h
  have color := (cols i).side_mu _ (Y i).pos d j t
  let v := (Y i).side d j t
  have right := shows v ((Y i).side_indep d j t) (range_hit i d j t) color.1 color.2
  have eq : ![v 0,v 1,v 2] = v := by funext k; fin_cases k <;> rfl
  have meet := (sides i d j t).common right
  change x ∈ Tri v at hx
  exact meet x (by change x ∈ Tri ![v 0,v 1,v 2]; rw [eq]; exact hx)

include fit cols lat range_hit in
theorem closed_output (d : Domain K) :
    ∃ G : Output Q, G.H ≤ 332 * Nat.card N.Index + m * 774 ∧
      ((∀ i, (Y i).Rational) → C.Rational → G.Rational) := by
  obtain ⟨L,base,sides,rL⟩ := N.filled_channels Y fit
  have sub : N.closedRest ⊆ K := closure_minimal (diff_subset.trans interior_subset)
    d.compact.isClosed
  obtain ⟨n,small,H,shows,rH⟩ := C.fill_marked sub (N.weight Y) E corr
  have common := N.common_closed Y C E corr cols lat range_hit sides shows
  obtain ⟨G,num,rat⟩ := N.combine_fill d L H base common
  refine ⟨G,?_,fun hy hc => rat (rL hy) (rH hc (N.weight_rat Y hy))⟩
  rw [num,N.channelFill_count,Nat.card_eq_fintype_card (α:=Fin n),Fintype.card_fin]
  exact Nat.add_le_add_left small _

#print axioms CarriesSides
#print axioms filled_channels
#print axioms common_closed
#print axioms closed_output
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
