import TetPassage
import RouteOpenings
import ProjectInterior

/-!
# Transport of a single passage to its actual parent

The two ordered restrictions of one homogeneous equivalence fix the
reference passage. Its closed traces coincide with the chosen openings
even if another chart reverses the order of the two unmarked vertices.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
open Set Cubical
noncomputable section

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {i : p.Leftover} {a : R.Next (.inr i)} {T : Set X} {y : Mark T}
  (P : M.Passage A i a y)

structure Endpoints where
  moving : Bool
  start : M.OutChart A (R.port i a)
  finish : OpeningChart T y.val (A.weight (R.track.path (R.port i a)))
  start_map : start.e = P.e
  finish_map : finish.e = P.e
  start_ref : start.ref = TetPassage.entry moving
  finish_ref : finish.ref = TetPassage.exit moving

theorem endpoints : Nonempty P.Endpoints := by
  obtain ⟨C,D,ce,de,⟨cr,dr⟩|⟨cr,dr⟩⟩ := P.openings
  · exact ⟨⟨false,C,D,ce,de,cr,dr⟩⟩
  · exact ⟨⟨true,C,D,ce,de,cr,dr⟩⟩

def ends : P.Endpoints := Classical.choice P.endpoints

abbrev moving := P.ends.moving
abbrev start := P.ends.start
abbrev finish := P.ends.finish

def region : Set X := Projection.F P.e.toLinearMap '' TetPassage.solid P.moving

theorem start_cap : P.start.cap =
    Projection.F P.e.toLinearMap '' Aperture.cap (TetPassage.entry P.moving) := by
  rw [OpeningChart.cap,start,P.ends.start_map,P.ends.start_ref]

theorem finish_cap : P.finish.cap =
    Projection.F P.e.toLinearMap '' Aperture.cap (TetPassage.exit P.moving) := by
  rw [OpeningChart.cap,finish,P.ends.finish_map,P.ends.finish_ref]

theorem start_corner (j : Fin 4) : P.start.corner j =
    Projection.F P.e.toLinearMap (Aperture.corner (TetPassage.entry P.moving) j) := by
  rw [OpeningChart.corner,start,P.ends.start_map,P.ends.start_ref]

theorem finish_corner (j : Fin 4) : P.finish.corner j =
    Projection.F P.e.toLinearMap (Aperture.corner (TetPassage.exit P.moving) j) := by
  rw [OpeningChart.corner,finish,P.ends.finish_map,P.ends.finish_ref]

theorem region_sub : P.region ⊆ p.piece R.split (R.owner (R.port i a)) :=
  (image_mono (TetPassage.subset P.moving)).trans P.body_image.subset

theorem injective_on : InjOn (Projection.F P.e.toLinearMap) (Tet TetPassage.v) :=
  Projection.injOn_of_homogeneous P.e.injective P.realizes.positive

theorem region_pos : Projection.PositiveOn P.e.toLinearMap (TetPassage.solid P.moving) :=
  fun _ hx => P.realizes.positive (TetPassage.subset P.moving hx)

theorem region_hull : P.region = convexHull ℝ (P.start.cap ∪ P.finish.cap) := by
  have pos : Projection.PositiveOn P.e.toLinearMap
      (Aperture.cap (TetPassage.entry P.moving) ∪ Aperture.cap (TetPassage.exit P.moving)) :=
    fun _ hx => P.region_pos (subset_convexHull ℝ _ hx)
  rw [region,TetPassage.solid,Projection.image_convexHull pos,image_union,
    P.start_cap,P.finish_cap]

theorem separate : Disjoint P.start.cap P.finish.cap := by
  have incl : Aperture.cap (TetPassage.entry P.moving) ∪
      Aperture.cap (TetPassage.exit P.moving) ⊆ Tet TetPassage.v :=
    (subset_convexHull ℝ _).trans (TetPassage.subset _)
  rw [P.start_cap,P.finish_cap,disjoint_iff_inter_eq_empty,
    ← P.injective_on.image_inter (subset_union_left.trans incl) (subset_union_right.trans incl),
    disjoint_iff_inter_eq_empty.mp (TetPassage.separate _),image_empty]

theorem entry_trace : P.region ∩ R.face (R.port i a) = P.start.cap := by
  have eq := P.injective_on.image_inter (TetPassage.subset P.moving)
    (opposite_facet TetPassage.ind 3).1.2.2.2.1
  rw [TetPassage.entry_trace,P.entry_image] at eq
  exact eq.symm.trans P.start_cap.symm

theorem exit_trace : P.region ∩ T = P.finish.cap := by
  have eq := P.injective_on.image_inter (TetPassage.subset P.moving)
    (opposite_facet TetPassage.ind 2).1.2.2.2.1
  rw [TetPassage.exit_trace,P.exit_image] at eq
  exact eq.symm.trans P.finish_cap.symm

theorem region_trace :
    P.region ∩ frontier (p.piece R.split (R.owner (R.port i a))) = P.start.cap ∪ P.finish.cap := by
  have compact : IsCompact (Tet TetPassage.v) := (finite_range _).isCompact_convexHull
  have eq := P.injective_on.image_inter (TetPassage.subset P.moving)
    compact.isClosed.frontier_subset
  have fr : Projection.F P.e.toLinearMap '' frontier (Tet TetPassage.v) =
      frontier (p.piece R.split (R.owner (R.port i a))) :=
    (Projection.image_frontier P.e P.realizes.positive compact).trans
      (congrArg frontier P.body_image)
  rw [TetPassage.trace,image_union,fr] at eq
  exact eq.symm.trans (congrArg₂ (· ∪ ·) P.start_cap.symm P.finish_cap.symm)

theorem start_match (O : M.Openings A) :
    P.start.cap = (O.outside (R.port i a)).cap ∧
    range P.start.ring = range (O.outside (R.port i a)).ring :=
  P.start.same_opening _ rfl rfl rfl

theorem finish_split (O : M.Openings A) (h : R.split i)
    (B : M.Passage A i a (M.middle i h a)) :
    B.finish.cap = (O.inside i h a).cap ∧
    range B.finish.ring = range (O.inside i h a).ring :=
  B.finish.same_opening _ rfl rfl rfl

theorem finish_unsplit (O : M.Openings A)
    (B : M.Passage A i a (M.mark (R.port i (R.mate i a)))) :
    B.finish.cap = (O.outside (R.port i (R.mate i a))).cap ∧
    range B.finish.ring = range (O.outside (R.port i (R.mate i a))).ring :=
  B.finish.same_opening _ rfl rfl (A.weight_turn (R.port i a)).symm

#print axioms endpoints
#print axioms start_cap
#print axioms finish_cap
#print axioms start_corner
#print axioms finish_corner
#print axioms region_sub
#print axioms injective_on
#print axioms region_pos
#print axioms region_hull
#print axioms separate
#print axioms entry_trace
#print axioms exit_trace
#print axioms region_trace
#print axioms start_match
#print axioms finish_split
#print axioms finish_unsplit

end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
