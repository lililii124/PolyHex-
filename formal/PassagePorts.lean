import PassageOrder
import RouteFrames
import RouteMarks
import RoutePieces

/-!
# Weighted tetrahedral passages on actual routes

The entry is the retained outer incidence. The exit is its mate for
an unsplit tetrahedron and the internal face for a split child. The
reference map uses the common weights of the path through that cell.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} (M : R.RouteMarks) (A : R.RouteFrames)
  (i : p.Leftover) (a : R.Next (.inr i))

structure Passage {T : Set X} (y : Mark T) where
  perm : Equiv.Perm (Fin 4)
  vertices : Fin 4 → X
  ordering : vertices = p.port_vertices R.split i (R.slot i a) ∘ perm
  independent : AffineIndependent ℝ vertices
  body : Tet vertices = p.piece R.split (R.owner (R.port i a))
  entry : R.face (R.port i a) = opposite vertices 3
  exit : T = opposite vertices 2
  marks :
    ((M.mark (R.port i a)).val = vertices 0 ∧ y.val = vertices 0) ∨
    ((M.mark (R.port i a)).val = vertices 2 ∧ y.val = vertices 3)
  e : Projection.H ≃ₗ[ℝ] Projection.H
  realizes : Frame.Realizes e.toLinearMap Frame.referenceTetra vertices
    (fun k => A.weight (R.track.path (R.port i a)) (vertices k))

private theorem make_passage {T : Set X} {y : Mark T}
    (dst : Facet (p.piece R.split (R.owner (R.port i a))) T)
    (ne : R.face (R.port i a) ≠ T) (pair : PairedMark (M.mark (R.port i a)) y) :
    Nonempty (M.Passage A i a y) := by
  have src := R.owner_facet (R.port i a)
  have eq : p.piece R.split (R.owner (R.port i a)) =
      Tet (p.port_vertices R.split i (R.slot i a)) :=
    p.port_body R.split i _
  rw [eq] at src dst
  obtain ⟨σ,ind,body,entry,exit,marks,e,realizes⟩ :=
    passage_frame (p.port_independent R.split i (R.slot i a)) src dst ne pair
      _ (A.positive (R.track.path (R.port i a)))
  exact ⟨⟨σ,_,rfl,ind,body.trans eq.symm,entry,exit,marks,e,realizes⟩⟩

theorem split_passage (h : R.split i) (a : R.Next (.inr i)) :
    Nonempty (M.Passage A i a (M.middle i h a)) :=
  M.make_passage A i a (R.inner_facets i h a).1 (R.inner_ne i h a) (M.pass i h a)

theorem unsplit_passage (h : ¬ R.split i) (a : R.Next (.inr i)) :
    Nonempty (M.Passage A i a (M.mark (R.port i (R.mate i a)))) := by
  refine M.make_passage A i a ?_ (R.distinct_faces i a) (M.pair i a)
  rw [R.unsplit_pair h a (R.mate i a)]
  exact R.owner_facet _

namespace Passage
variable {M A i a} {T : Set X} {y : Mark T} (P : M.Passage A i a y)

theorem body_image :
    Projection.F P.e.toLinearMap '' Tet Frame.referenceTetra =
      p.piece R.split (R.owner (R.port i a)) :=
  P.realizes.hull.trans P.body

theorem facet_image (k : Fin 4) :
    Projection.F P.e.toLinearMap '' opposite Frame.referenceTetra k = opposite P.vertices k := by
  have pos : Projection.PositiveOn P.e.toLinearMap (Frame.referenceTetra '' (univ \ {k})) := by
    rintro _ ⟨j,_,rfl⟩
    rw [P.realizes.denominators]
    exact P.realizes.weights j
  have send : Projection.F P.e.toLinearMap ∘ Frame.referenceTetra = P.vertices :=
    funext P.realizes.vertices
  rw [opposite,Projection.image_convexHull pos,image_image]
  exact congrArg (fun v : Fin 4 → X => opposite v k) send

theorem entry_image :
    Projection.F P.e.toLinearMap '' opposite Frame.referenceTetra 3 = R.face (R.port i a) :=
  (P.facet_image 3).trans P.entry.symm

theorem exit_image :
    Projection.F P.e.toLinearMap '' opposite Frame.referenceTetra 2 = T :=
  (P.facet_image 2).trans P.exit.symm

end Passage

#print axioms Passage
#print axioms split_passage
#print axioms unsplit_passage
#print axioms Passage.body_image
#print axioms Passage.facet_image
#print axioms Passage.entry_image
#print axioms Passage.exit_image

end PolyHex.Prescribed.Peaks.Retained.RouteMarks
