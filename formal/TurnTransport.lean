import PyramidChart
import OpeningCharts
import BandBoundary
import TurnContact
import ProjectInterior

/-!
# Both pyramid turns in one chart of an actual parent

Once the marked base edge is ordered, one fitted chart gives both
possible turns. Its orientation at the base is fixed while the turn
at the exit can be chosen separately. All traces refer to closed sets.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks
open Set Cubical
open Frame (referencePyramid orient)

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} (M : R.RouteMarks) (A : R.RouteFrames) (f : Fin F)

structure TurnChart where
  C : OpeningChart (R.face (R.leaf f)) (M.mark (R.leaf f)).val
    (A.weight (R.track.path (R.leaf f)))
  source : C.ref = Turns.exitTri
  whole : Projection.F C.e.toLinearMap '' Turns.roof = p.piece R.split (R.owner (R.leaf f))
  orientation : Bool
  w : Fin 5 → ℝ
  frame : Frame.Realizes C.e.toLinearMap referencePyramid
    (Q.pyramid f (z f) ∘ orient (s.pick f) orientation) w

theorem turn_chart : Nonempty (M.TurnChart A f) := by
  obtain ⟨C,source,whole,b,w,frame⟩ := M.pyramid_chart A f
  exact ⟨⟨C,source,whole,b,w,frame⟩⟩

namespace TurnChart
noncomputable section
variable {M A f} (T : M.TurnChart A f)

def body (b : Bool) (k : Fin 4) : Set X :=
  Projection.F T.C.e.toLinearMap '' Turns.band b k

def slice (b : Bool) (j : Fin 5) : Set X :=
  Projection.F T.C.e.toLinearMap '' Turns.plate b j

theorem positive : Projection.PositiveOn T.C.e.toLinearMap Turns.roof := T.frame.positive

theorem injective_on : InjOn (Projection.F T.C.e.toLinearMap) Turns.roof :=
  Projection.injOn_of_homogeneous T.C.e.injective T.positive

theorem band_positive (b : Bool) (k : Fin 4) :
    Projection.PositiveOn T.C.e.toLinearMap (Turns.band b k) :=
  fun _ hx => T.positive (Turns.band_sub b k hx)

theorem contained (b : Bool) (k : Fin 4) :
    T.body b k ⊆ p.piece R.split (R.owner (R.leaf f)) :=
  (image_mono (Turns.band_sub b k)).trans T.whole.subset

theorem inside (b : Bool) (k : Fin 4) (lo : k ≠ 0) (hi : k ≠ 3) :
    T.body b k ⊆ interior (p.piece R.split (R.owner (R.leaf f))) := by
  rw [← T.whole, ← Projection.image_interior T.C.e T.positive]
  exact image_mono (Turns.band_interior b k lo hi)

private theorem ordered_base (i : Fin 4) (b : Bool) (j : Fin 4) :
    ∃ k : Fin 4, orient i b j.castSucc = k.castSucc := by
  revert i b j
  decide

private theorem ordered_cover (i : Fin 4) (b : Bool) (k : Fin 4) :
    ∃ j : Fin 4, orient i b j.castSucc = k.castSucc := by
  revert i b k
  decide

private theorem base_vertex (Q : Grid K F q) (f : Fin F) (a : X) (j : Fin 4) :
    Q.pyramid f a j.castSucc = (Q.quad f).v j := by fin_cases j <;> rfl

theorem base_vertices :
    Projection.F T.C.e.toLinearMap '' range (fun j : Fin 4 => referencePyramid j.castSucc) =
      range (Q.quad f).v := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    obtain ⟨k,hk⟩ := ordered_base (s.pick f) T.orientation j
    rw [T.frame.vertices,Function.comp_apply,hk,base_vertex]
    exact mem_range_self _
  · rintro _ ⟨k,rfl⟩
    obtain ⟨j,hj⟩ := ordered_cover (s.pick f) T.orientation k
    refine ⟨_,mem_range_self j,?_⟩
    rw [T.frame.vertices,Function.comp_apply,hj,base_vertex]

theorem image_base : Projection.F T.C.e.toLinearMap '' Turns.base = (Q.quad f).body := by
  have pos : Projection.PositiveOn T.C.e.toLinearMap
      (range (fun j : Fin 4 => referencePyramid j.castSucc)) := by
    rintro _ ⟨j,rfl⟩
    exact T.positive (subset_convexHull ℝ _ (mem_range_self _))
  rw [Turns.base,Projection.image_convexHull pos,T.base_vertices,Quad.body]

theorem image_exit :
    Projection.F T.C.e.toLinearMap '' Aperture.cap Turns.exitTri = T.C.cap := by
  rw [OpeningChart.cap,T.source]

theorem slice_zero (b : Bool) : T.slice b 0 = (Q.quad f).body := by
  rw [slice,Turns.plate_zero,T.image_base]

theorem slice_last (b : Bool) : T.slice b 4 = T.C.cap := by
  rw [slice,Turns.plate_last,T.image_exit]

theorem trace (b : Bool) (k : Fin 4) :
    T.body b k ∩ frontier (p.piece R.split (R.owner (R.leaf f))) =
      if k = 0 then (Q.quad f).body else if k = 3 then T.C.cap else ∅ := by
  rw [body, ← T.whole, ← Projection.image_frontier T.C.e T.positive Turns.roof_compact,
    ← Projection.image_inter T.injective_on (Turns.band_sub b k)
      Turns.roof_compact.isClosed.frontier_subset, Turns.band_frontier]
  by_cases lo : k = 0
  · rw [if_pos lo,if_pos lo,T.image_base]
  rw [if_neg lo,if_neg lo]
  by_cases hi : k = 3
  · rw [if_pos hi,if_pos hi,T.image_exit]
  rw [if_neg hi,if_neg hi,image_empty]

theorem next_body (b : Bool) {i j : Fin 4} (h : i.val + 1 = j.val) :
    T.body b i ∩ T.body b j = T.slice b i.succ := by
  rw [body,body,← Projection.image_inter T.injective_on
    (Turns.band_sub b i) (Turns.band_sub b j),Turns.next_band b h,slice]

theorem apart (b : Bool) {i j : Fin 4} (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    Disjoint (T.body b i) (T.body b j) := by
  rw [disjoint_iff_inter_eq_empty,body,body,← Projection.image_inter T.injective_on
    (Turns.band_sub b i) (Turns.band_sub b j),
    disjoint_iff_inter_eq_empty.mp (Turns.apart b h),image_empty]

#print axioms TurnChart
#print axioms turn_chart
#print axioms body
#print axioms slice
#print axioms positive
#print axioms injective_on
#print axioms band_positive
#print axioms contained
#print axioms inside
#print axioms base_vertices
#print axioms image_base
#print axioms image_exit
#print axioms slice_zero
#print axioms slice_last
#print axioms trace
#print axioms next_body
#print axioms apart

end
end TurnChart
end PolyHex.Prescribed.Peaks.Retained.RouteMarks
