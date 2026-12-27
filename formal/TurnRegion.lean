import TurnTransport
import RouteOpenings

/-!
# Traces and endpoint coordinates of one transported pyramid chain

The last band meets the selected lateral face in the closed aperture.
The entire four-band chain also meets it along the original base edge.
The two contacts are disjoint and the latter survives both turns.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
open Set Cubical
noncomputable section

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {f : Fin F}
  (T : M.TurnChart A f)

def region (b : Bool) : Set X := ⋃ k, T.body b k

theorem region_sub (b : Bool) :
    T.region b ⊆ p.piece R.split (R.owner (R.leaf f)) :=
  iUnion_subset (T.contained b)

theorem start_corner (b : Bool) (j : Fin 4) :
    Projection.F T.C.e.toLinearMap (Turns.layer b 0 j) =
      Q.pyramid f (z f) (Frame.orient (s.pick f) T.orientation j.castSucc) := by
  rw [Turns.layer_zero,T.frame.vertices,Function.comp_apply]

theorem finish_corner (b : Bool) (j : Fin 4) :
    Projection.F T.C.e.toLinearMap (Turns.layer b 4 j) =
      T.C.corner (if b then j+1 else j) := by
  rw [Turns.layer_last,OpeningChart.corner,T.source]

theorem finish_match (O : M.Openings A) :
    T.C.cap = (O.outside (R.leaf f)).cap ∧
    range T.C.ring = range (O.outside (R.leaf f)).ring :=
  T.C.same_opening _ rfl rfl rfl

theorem across (O : M.Openings A) :
    T.C.cap = (O.outside (R.track.rev (R.leaf f))).cap ∧
    range T.C.ring = range (O.outside (R.track.rev (R.leaf f))).ring :=
  M.outer_match A (R.leaf f) _ _

theorem body_hull (b : Bool) (k : Fin 4) :
    T.body b k = convexHull ℝ (T.slice b k.castSucc ∪ T.slice b k.succ) := by
  have hp : Projection.PositiveOn T.C.e.toLinearMap
      (Turns.plate b k.castSucc ∪ Turns.plate b k.succ) :=
    fun _ hx => T.positive (union_subset (Turns.plate_sub _ _) (Turns.plate_sub _ _) hx)
  rw [body,Turns.band_hull,Projection.image_convexHull hp,image_union,slice,slice]

theorem start_trace (b : Bool) :
    T.body b 0 ∩ frontier (p.piece R.split (R.owner (R.leaf f))) = (Q.quad f).body :=
  T.trace b 0

theorem finish_trace (b : Bool) :
    T.body b 3 ∩ frontier (p.piece R.split (R.owner (R.leaf f))) = T.C.cap :=
  T.trace b 3

theorem region_trace (b : Bool) :
    T.region b ∩ frontier (p.piece R.split (R.owner (R.leaf f))) =
      (Q.quad f).body ∪ T.C.cap := by
  apply Subset.antisymm
  · rintro x ⟨h,hf⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    have trace := (T.trace b k).subset ⟨hk,hf⟩
    split at trace
    · exact Or.inl trace
    split at trace
    · exact Or.inr trace
    exact trace.elim
  · rintro x (h|h)
    · obtain ⟨hz,hf⟩ := (T.start_trace b).symm.subset h
      exact ⟨mem_iUnion.mpr ⟨0,hz⟩,hf⟩
    · obtain ⟨hz,hf⟩ := (T.finish_trace b).symm.subset h
      exact ⟨mem_iUnion.mpr ⟨3,hz⟩,hf⟩

theorem separate : Disjoint (Q.quad f).body T.C.cap :=
  (T.apart false (i := 0) (j := 3) (by decide)).mono
    ((T.start_trace false).symm.subset.trans inter_subset_left)
    ((T.finish_trace false).symm.subset.trans inter_subset_left)

private theorem lateral_boundary :
    R.face (R.leaf f) ⊆ frontier (p.piece R.split (R.owner (R.leaf f))) := by
  have facet := (R.owner_facet (R.leaf f)).1
  intro x hx
  exact ⟨subset_closure (facet.2.2.2.1 hx),
    fun hi => facet.2.1 (FacetGeometry.extreme_interior facet.2.2.2 hi hx)⟩

theorem exit_trace (b : Bool) : T.body b 3 ∩ R.face (R.leaf f) = T.C.cap := by
  refine Subset.antisymm ((inter_subset_inter (Subset.refl _) lateral_boundary).trans
    (T.finish_trace b).subset) ?_
  exact subset_inter ((T.finish_trace b).symm.subset.trans inter_subset_left) T.C.cap_sub

theorem lateral_trace (b : Bool) :
    T.region b ∩ R.face (R.leaf f) = Q.edge (s.edgeId f) ∪ T.C.cap := by
  have side : (Q.quad f).body ∩ R.face (R.leaf f) = Q.edge (s.edgeId f) := by
    rw [inter_comm,R.face_leaf]
    exact p.side_trace (mem_univ _) _
  rw [← side]
  apply Subset.antisymm
  · rintro x ⟨hr,hf⟩
    rcases (T.region_trace b).subset ⟨hr,lateral_boundary hf⟩ with h|h
    · exact Or.inl ⟨h,hf⟩
    · exact Or.inr h
  · rintro x (⟨hb,hf⟩|hc)
    · exact ⟨((T.region_trace b).symm.subset (Or.inl hb)).1,hf⟩
    · exact ⟨((T.region_trace b).symm.subset (Or.inr hc)).1,T.C.cap_sub hc⟩

#print axioms region
#print axioms region_sub
#print axioms start_corner
#print axioms finish_corner
#print axioms finish_match
#print axioms across
#print axioms body_hull
#print axioms start_trace
#print axioms finish_trace
#print axioms region_trace
#print axioms separate
#print axioms exit_trace
#print axioms lateral_trace

end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
