import ColorRealized

/-!
# The same chart transports the ring triangles and the column phases

The split and unsplit passage choices retain the actual exit mark in
addition to the support and trace information.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  (O : M.Openings A)
  {E : Marking Q} (L : M.Phases E) (i : p.Leftover) (a : R.Next (.inr i))
open scoped Classical

theorem colored_endpoints :
    ∃ (S : Set X) (y : Mark S) (P : M.Passage A i a y) (D : Aperture.Tile → Set X),
      P.Fits O L ∧ P.region = O.stage i a ∧
      O.Trace (R.owner (R.port i a)) (R.turnNeighbor i a) D ∧
      ∀ k : Fin 7, D (some k) ∈ range P.finish.ring := by
  by_cases cut : R.split i
  · obtain ⟨P⟩ := M.split_passage A i cut a
    obtain ⟨cap,rings⟩ := P.finish_split O cut
    refine ⟨_,_,P,(O.inside i cut a).tile,Passage.fits_split O L cut P,?_,?_,?_⟩
    · rw [P.region_hull,(P.start_match O).1,cap,stage,turnCap,dif_pos cut]
    · rw [turnNeighbor,if_pos cut]
      exact Or.inr ⟨i,a,cut,rfl,rfl,rfl⟩
    · intro k
      rw [rings]
      exact mem_range_self k
  · obtain ⟨P⟩ := M.unsplit_passage A i cut a
    obtain ⟨cap,rings⟩ := P.finish_unsplit O
    refine ⟨_,_,P,(O.outside (R.port i (R.mate i a))).tile,Passage.fits_unsplit O L P,?_,?_,?_⟩
    · rw [P.region_hull,(P.start_match O).1,cap,stage,turnCap,dif_neg cut]
    · rw [turnNeighbor,if_neg cut]
      exact Or.inl ⟨_,R.unsplit_pair cut (R.mate i a) a,rfl,rfl⟩
    · intro k
      rw [rings]
      exact mem_range_self k

theorem colored_rings :
    ∃ (S : Set X) (y : Mark S) (P : M.Passage A i a y), P.Fits O L ∧ P.region = O.stage i a ∧
      ∀ {v D}, O.Trace (R.owner (R.port i a)) v D → ∀ k : Fin 7, D (some k) ∈
        (fun W => Projection.F P.e.toLinearMap '' W) ''
          (range (Aperture.ring (TetPassage.entry P.moving)) ∪
            range (Aperture.ring (TetPassage.exit P.moving))) := by
  obtain ⟨_,_,P,E,fits,eq,exit,rings⟩ := O.colored_endpoints L i a
  refine ⟨_,_,P,fits,eq,?_⟩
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


#print axioms colored_endpoints
#print axioms colored_rings
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
