import RouteOpenings
import OpeningFaces

/-!
# The eight closed pieces of each selected triangle

Read the two traces from the two actual parent cells. Each is taken from
the appropriate outer or inner chart of the route. Equality of traces
is setwise, so numbering the two unmarked vertices differently is harmless.
-/
namespace PolyHex.Prescribed
open Set Cubical
namespace OpeningChart
variable {S T : Set X} {x y : X} {u v : X → ℝ}

theorem tile_range (C : OpeningChart S x u) :
    range C.tile = insert C.cap (range C.ring) := by
  ext a
  constructor
  · rintro ⟨(_|k),rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (mem_range_self k)
  · rintro (rfl|⟨k,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some k,rfl⟩

theorem tile_injective (C : OpeningChart S x u) : Function.Injective C.tile := by
  intro i j h
  by_contra ne
  exact (C.tile_contact i j ne).2 h.subset

theorem panel_match (C : OpeningChart S x u) (D : OpeningChart T y v)
    (eq : C.cap = D.cap ∧ range C.ring = range D.ring) :
    C.tile none = D.tile none ∧ range C.tile = range D.tile := by
  rw [C.tile_range,D.tile_range,eq.1,eq.2]
  exact ⟨eq.1,rfl⟩

#print axioms tile_range
#print axioms tile_injective
#print axioms panel_match

end OpeningChart

namespace Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

def Trace (u v : p.Part R.split) (C : Aperture.Tile → Set X) : Prop :=
  (∃ d, R.owner d = u ∧ R.owner (R.track.rev d) = v ∧ C = (O.outside d).tile) ∨
  (∃ (i : p.Leftover) (a : R.Next (.inr i)) (h : R.split i), R.owner (R.port i a) = u ∧
    R.owner (R.port i (R.mate i a)) = v ∧ C = (O.inside i h a).tile)

theorem trace_partition {u v C} (h : O.Trace u v C) :
    (⋃ i, C i) = p.piece R.split u ∩ p.piece R.split v ∧
    Function.Injective C ∧
    ∀ i j, i ≠ j → IsExtreme ℝ (C i) (C i ∩ C j) ∧ ¬ C i ⊆ C j := by
  rcases h with ⟨d,rfl,rfl,rfl⟩|⟨i,a,cut,rfl,rfl,rfl⟩
  · rw [R.crossing]
    exact ⟨(O.outside d).tile_cover,(O.outside d).tile_injective,(O.outside d).tile_contact⟩
  · exact ⟨(O.inside i cut a).tile_cover,(O.inside i cut a).tile_injective,
      (O.inside i cut a).tile_contact⟩

theorem trace_both {u v} (h : R.Step u v) :
    ∃ C D, O.Trace u v C ∧ O.Trace v u D ∧ C none = D none ∧ range C = range D := by
  rcases h with ⟨d,rfl,rfl⟩|⟨i,a,cut,rfl,rfl⟩
  · exact ⟨_,_,Or.inl ⟨d,rfl,rfl,rfl⟩,Or.inl ⟨R.track.rev d,rfl,rfl,rfl⟩,
      OpeningChart.panel_match _ _ (O.inherited d)⟩
  · exact ⟨_,_,Or.inr ⟨i,a,cut,rfl,rfl,rfl⟩,
      Or.inr ⟨i,R.mate i a,cut,rfl,by rw [R.mate_mate],rfl⟩,
      OpeningChart.panel_match _ _ (O.inserted i cut a)⟩

#print axioms Trace
#print axioms trace_partition
#print axioms trace_both

end Peaks.Retained.RouteMarks.Openings
end PolyHex.Prescribed
