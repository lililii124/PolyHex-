import CanonicalPlacement

/-!
# Ring triangles at the installed openings

The exit of a tetrahedral stage crosses to the paired child at a split
and through an inherited face otherwise. Matching ranges allows either
ordering of the two unmarked vertices on a selected triangle.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical
open scoped Classical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)
  (i : p.Leftover) (a : R.Next (.inr i))

theorem stage_endpoints :
    ∃ (S : Set X) (y : Mark S) (P : M.Passage A i a y) (D : Aperture.Tile → Set X),
      P.region = O.stage i a ∧
      O.Trace (R.owner (R.port i a)) (R.turnNeighbor i a) D ∧
      ∀ k : Fin 7, D (some k) ∈ range P.finish.ring := by
  by_cases cut : R.split i
  · obtain ⟨P⟩ := M.split_passage A i cut a
    obtain ⟨cap,rings⟩ := P.finish_split O cut
    refine ⟨_,_,P,(O.inside i cut a).tile,?_,?_,?_⟩
    · rw [P.region_hull,(P.start_match O).1,cap,stage,turnCap,dif_pos cut]
    · rw [turnNeighbor,if_pos cut]
      exact Or.inr ⟨i,a,cut,rfl,rfl,rfl⟩
    · intro k
      rw [rings]
      exact mem_range_self k
  · obtain ⟨P⟩ := M.unsplit_passage A i cut a
    obtain ⟨cap,rings⟩ := P.finish_unsplit O
    refine ⟨_,_,P,(O.outside (R.port i (R.mate i a))).tile,?_,?_,?_⟩
    · rw [P.region_hull,(P.start_match O).1,cap,stage,turnCap,dif_neg cut]
    · rw [turnNeighbor,if_neg cut]
      exact Or.inl ⟨_,R.unsplit_pair cut (R.mate i a) a,rfl,rfl⟩
    · intro k
      rw [rings]
      exact mem_range_self k

theorem stage_rings :
    ∃ (S : Set X) (y : Mark S) (P : M.Passage A i a y), P.region = O.stage i a ∧
      ∀ {v D}, O.Trace (R.owner (R.port i a)) v D → ∀ k : Fin 7, D (some k) ∈
        (fun W => Projection.F P.e.toLinearMap '' W) ''
          (range (Aperture.ring (TetPassage.entry P.moving)) ∪
            range (Aperture.ring (TetPassage.exit P.moving))) := by
  obtain ⟨_,_,P,E,eq,exit,rings⟩ := O.stage_endpoints i a
  refine ⟨_,_,P,eq,?_⟩
  intro v D tr k
  have step := O.window_step (W := D none) ⟨D,tr,rfl⟩
  rcases R.tet_steps i a step with rfl|rfl
  · have mem : D (some k) ∈ range P.start.ring := by
      rw [O.trace_unique tr (O.start_trace i a),(P.start_match O).2]
      exact mem_range_self k
    obtain ⟨j,hj⟩ := mem
    refine ⟨_,Or.inl (mem_range_self j),?_⟩
    rw [OpeningChart.ring,Passage.start,P.ends.start_map,P.ends.start_ref] at hj
    exact hj
  · have mem : D (some k) ∈ range P.finish.ring := by
      rw [O.trace_unique tr exit]
      exact rings k
    obtain ⟨j,hj⟩ := mem
    refine ⟨_,Or.inr (mem_range_self j),?_⟩
    rw [OpeningChart.ring,Passage.finish,P.ends.finish_map,P.ends.finish_ref] at hj
    exact hj

theorem turn_rings {f : Fin F} (T : M.TurnChart A f) {v D}
    (tr : O.Trace (R.owner (R.leaf f)) v D) (k : Fin 7) :
    D (some k) ∈ (fun W => Projection.F T.C.e.toLinearMap '' W) ''
      range (Aperture.ring Turns.exitTri) := by
  have step := O.window_step (W := D none) ⟨D,tr,rfl⟩
  have next := (R.leaf_step f v).mp step
  subst v
  have exit : O.Trace (R.owner (R.leaf f)) (R.owner (R.track.rev (R.leaf f)))
      (O.outside (R.leaf f)).tile := Or.inl ⟨R.leaf f,rfl,rfl,rfl⟩
  have mem : D (some k) ∈ range T.C.ring := by
    rw [O.trace_unique tr exit,(T.finish_match O).2]
    exact mem_range_self k
  obtain ⟨j,hj⟩ := mem
  refine ⟨_,mem_range_self j,?_⟩
  rw [OpeningChart.ring,T.source] at hj
  exact hj

#print axioms stage_endpoints
#print axioms stage_rings
#print axioms turn_rings
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
