import TetTransport

/-!
# The tetrahedral part of a marked path

A chosen system of openings determines the actual body of every
passage. The exit lies on the paired outer face at degree two and
on the new internal face at degree four.
-/

namespace PolyHex.Prescribed.Peaks.Retained
open Cubical Set
open scoped Classical
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

def turnFace (R : p.Retained s) (i : p.Leftover) (a : R.Next (.inr i)) : Set X :=
  if R.split i then R.inner i a else R.face (R.port i (R.mate i a))

namespace RouteMarks.Openings
variable (O : M.Openings A) (i : p.Leftover) (a : R.Next (.inr i))

def turnCap : Set X :=
  if h : R.split i then (O.inside i h a).cap else (O.outside (R.port i (R.mate i a))).cap

def stage : Set X := convexHull ℝ ((O.outside (R.port i a)).cap ∪ O.turnCap i a)

theorem stage_passage :
    ∃ T : Set X, ∃ y : Mark T, ∃ P : M.Passage A i a y,
      T = R.turnFace i a ∧ P.start.cap = (O.outside (R.port i a)).cap ∧
      P.finish.cap = O.turnCap i a ∧ P.region = O.stage i a := by
  by_cases h : R.split i
  · obtain ⟨P⟩ := M.split_passage A i h a
    have first := (P.start_match O).1
    have last : P.finish.cap = O.turnCap i a := by
      rw [turnCap,dif_pos h]
      exact (P.finish_split O h).1
    refine ⟨_,_,P,(if_pos h).symm,first,last,?_⟩
    rw [P.region_hull,first,last,stage]
  · obtain ⟨P⟩ := M.unsplit_passage A i h a
    have first := (P.start_match O).1
    have last : P.finish.cap = O.turnCap i a := by
      rw [turnCap,dif_neg h]
      exact (P.finish_unsplit O).1
    refine ⟨_,_,P,(if_neg h).symm,first,last,?_⟩
    rw [P.region_hull,first,last,stage]

theorem stage_sub : O.stage i a ⊆ p.piece R.split (R.owner (R.port i a)) := by
  obtain ⟨_,_,P,_,_,_,eq⟩ := O.stage_passage i a
  exact eq ▸ P.region_sub

theorem stage_entry : O.stage i a ∩ R.face (R.port i a) = (O.outside (R.port i a)).cap := by
  obtain ⟨_,_,P,_,first,_,eq⟩ := O.stage_passage i a
  rw [← eq,P.entry_trace,first]

theorem stage_exit : O.stage i a ∩ R.turnFace i a = O.turnCap i a := by
  obtain ⟨T,_,P,e,_,last,eq⟩ := O.stage_passage i a
  rw [← eq,← e,P.exit_trace,last]

theorem stage_trace :
    O.stage i a ∩ frontier (p.piece R.split (R.owner (R.port i a))) =
      (O.outside (R.port i a)).cap ∪ O.turnCap i a := by
  obtain ⟨_,_,P,_,first,last,eq⟩ := O.stage_passage i a
  rw [← eq,P.region_trace,first,last]

theorem stage_separate : Disjoint (O.outside (R.port i a)).cap (O.turnCap i a) := by
  obtain ⟨_,_,P,_,first,last,_⟩ := O.stage_passage i a
  rw [← first,← last]
  exact P.separate

theorem stage_mate (h : ¬ R.split i) :
    O.stage i (R.mate i a) = O.stage i a := by
  have eq := congrArg (fun b => (O.outside (R.port i b)).cap) (R.mate_mate i a)
  dsimp only at eq
  rw [stage,stage,turnCap,turnCap,dif_neg h,dif_neg h,eq,union_comm]

theorem stage_inter (h : R.split i) :
    O.stage i a ∩ O.stage i (R.mate i a) = (O.inside i h a).cap := by
  have fst := O.stage_exit i a
  have snd := O.stage_exit i (R.mate i a)
  rw [turnFace,if_pos h,turnCap,dif_pos h] at fst
  rw [turnFace,if_pos h,turnCap,dif_pos h,← (O.inserted i h a).1] at snd
  refine Set.Subset.antisymm ?_ (subset_inter
    (fst.symm.subset.trans inter_subset_left) (snd.symm.subset.trans inter_subset_left))
  rintro x ⟨ha,hb⟩
  exact fst.subset ⟨ha,O.stage_sub i a ha,O.stage_sub i (R.mate i a) hb⟩

theorem stage_avoids (B : Set X)
    (fac : Facet (p.piece R.split (R.owner (R.port i a))) B)
    (n : B ≠ R.face (R.port i a)) (m : B ≠ R.turnFace i a) :
    O.stage i a ∩ B = ∅ := by
  obtain ⟨T,_,P,e,_,_,eq⟩ := O.stage_passage i a
  rw [← P.body] at fac
  obtain ⟨k,rfl,_⟩ := (tet_facet_iff P.independent _).mp fac
  have h3 : k ≠ 3 := by rintro rfl; exact n P.entry.symm
  have h2 : k ≠ 2 := by rintro rfl; exact m (P.exit.symm.trans e)
  have sep := P.injective_on.image_inter (TetPassage.subset P.moving)
    (opposite_facet TetPassage.ind k).1.2.2.2.1
  rw [TetPassage.other_trace _ h3 h2,image_empty,P.facet_image] at sep
  rw [← eq]
  exact sep.symm

#print axioms stage_passage
#print axioms stage_sub
#print axioms stage_entry
#print axioms stage_exit
#print axioms stage_trace
#print axioms stage_separate
#print axioms stage_mate
#print axioms stage_inter
#print axioms stage_avoids

end RouteMarks.Openings
end
end PolyHex.Prescribed.Peaks.Retained
