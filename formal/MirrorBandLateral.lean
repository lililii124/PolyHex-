import MirrorBandPanels
import MirrorBandRealized
import ResidualBoundary

/-!
# Every closed lateral interface is covered by its sixteen triangles
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}
  {Y : Fin B.size → Frustum}

theorem Realized.lateral (h : O.Realized b u B Y) (j : Fin B.size) :
    B.lateral j = ⋃ d, ⋃ i, ⋃ t, Tri ((Y j).side d i t) := by
  have labels : ∀ f : Fin 6, f.val < 4 ↔ ∃ i, MirrorBand.side i = f := by decide
  ext x
  constructor
  · rintro ⟨f,lt,hit⟩
    obtain ⟨i,rfl⟩ := (labels f).mp lt
    rw [(h.fits j).facet] at hit
    simp only [mem_iUnion] at hit ⊢
    obtain ⟨d,t,hit⟩ := hit
    exact ⟨d,i,t,hit⟩
  · simp only [mem_iUnion]
    rintro ⟨d,i,t,hit⟩
    refine ⟨MirrorBand.side i,(labels _).mpr ⟨i,rfl⟩,?_⟩
    rw [(h.fits j).facet]
    exact mem_iUnion.mpr ⟨d,mem_iUnion.mpr ⟨t,hit⟩⟩

theorem Realized.rest_eq (h : O.Realized b u B Y) (j : Fin B.size) :
    B.rest ∩ (B.hex j).cell.body = ⋃ d, ⋃ i, ⋃ t, Tri ((Y j).side d i t) :=
  (h.placed.lateral_eq j).trans (h.lateral j)

#print axioms Realized.lateral
#print axioms Realized.rest_eq
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
