import PyramidChart
import PassageCharts
import OpeningMatch
import SelectedFaces
import ApertureCover

/-!
# Compatible openings on the geometric routes

Both sides of a crossing see the same closed cap and the same seven
triangles. This includes the new inner interfaces at four-way splits.
Agreement is a property of every pair of admissible charts, so the
choice of the order in a neighboring cell is immaterial.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks
variable {R : p.Retained s} (M : R.RouteMarks) (A : R.RouteFrames)

abbrev OutChart (d : R.Dart) :=
  OpeningChart (R.face d) (M.mark d).val (A.weight (R.track.path d))

abbrev InChart (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :=
  OpeningChart (R.inner i a) (M.middle i h a).val (A.weight (R.track.path (R.port i a)))

theorem out_chart (d : R.Dart) : Nonempty (M.OutChart A d) := by
  rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
  · obtain ⟨C,_⟩ := M.pyramid_chart A f
    exact ⟨C⟩
  · by_cases h : R.split i
    · obtain ⟨P⟩ := M.split_passage A i h a
      obtain ⟨C,_⟩ := P.openings
      exact ⟨C⟩
    · obtain ⟨P⟩ := M.unsplit_passage A i h a
      obtain ⟨C,_⟩ := P.openings
      exact ⟨C⟩

theorem in_chart (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :
    Nonempty (M.InChart A i h a) := by
  obtain ⟨P⟩ := M.split_passage A i h a
  obtain ⟨_,D,_⟩ := P.openings
  exact ⟨D⟩

theorem outer_match (d : R.Dart)
    (C : M.OutChart A d) (D : M.OutChart A (R.track.rev d)) :
    C.cap = D.cap ∧ range C.ring = range D.ring :=
  C.same_opening D (R.face_rev d).symm (M.same d).symm (A.weight_rev d).symm

theorem inner_match (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i))
    (C : M.InChart A i h a) (D : M.InChart A i h (R.mate i a)) :
    C.cap = D.cap ∧ range C.ring = range D.ring :=
  C.same_opening D (R.inner_mate i a).symm (M.shared i h a).symm
    (A.weight_turn (R.port i a)).symm

/-- The exit of an unsplit passage uses the weights of its entry.
    These also synchronize with the next cell across the other port. -/
theorem exit_match (i : p.Leftover) (a : R.Next (.inr i))
    (C : OpeningChart (R.face (R.port i (R.mate i a)))
      (M.mark (R.port i (R.mate i a))).val (A.weight (R.track.path (R.port i a))))
    (D : M.OutChart A (R.track.rev (R.port i (R.mate i a)))) :
    C.cap = D.cap ∧ range C.ring = range D.ring :=
  C.same_opening D (R.face_rev _).symm (M.same _).symm
    ((A.weight_turn (R.port i a)).symm.trans (A.weight_rev _).symm)

structure Openings where
  outside : ∀ d, M.OutChart A d
  inside : ∀ i h a, M.InChart A i h a

theorem openings_exist : Nonempty (M.Openings A) :=
  ⟨⟨fun d => Classical.choice (M.out_chart A d),
    fun i h a => Classical.choice (M.in_chart A i h a)⟩⟩

namespace Openings
variable {M A} (O : M.Openings A)

theorem inherited (d : R.Dart) :
    (O.outside d).cap = (O.outside (R.track.rev d)).cap ∧
    range (O.outside d).ring = range (O.outside (R.track.rev d)).ring :=
  M.outer_match A d _ _

theorem inserted (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :
    (O.inside i h a).cap = (O.inside i h (R.mate i a)).cap ∧
    range (O.inside i h a).ring = range (O.inside i h (R.mate i a)).ring :=
  M.inner_match A i h a _ _

theorem outside_cover (d : R.Dart) :
    R.face d = (O.outside d).cap ∪ ⋃ k, (O.outside d).ring k :=
  (O.outside d).image_tri.symm.trans (Aperture.image_cover _ _)

theorem inside_cover (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :
    R.inner i a = (O.inside i h a).cap ∪ ⋃ k, (O.inside i h a).ring k :=
  (O.inside i h a).image_tri.symm.trans (Aperture.image_cover _ _)

end Openings

#print axioms out_chart
#print axioms in_chart
#print axioms outer_match
#print axioms inner_match
#print axioms exit_match
#print axioms openings_exist
#print axioms Openings.inherited
#print axioms Openings.inserted
#print axioms Openings.outside_cover
#print axioms Openings.inside_cover

end Retained.RouteMarks
end PolyHex.Prescribed.Peaks
