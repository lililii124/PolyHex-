import PlacedChannels
import LateralRest

/-!
# Lateral faces of the installed channels

Each installed frustum meets the parent boundary and every other
frustum of that parent only on its two end faces. Thus all four
lateral faces belong to the boundary of the closed remainder.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Placed
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {u : p.Part R.split} {b : Fin F → Bool} {B : O.Batch u} (h : O.Placed b u B)

include h

theorem ends_boundary (i : Fin B.size) :
    (B.hex i).cell.body ∩ frontier (p.piece R.split u) ⊆
      ((B.hex i).face 4).body ∪ ((B.hex i).face 5).body := by
  cases h with
  | pyramid f T =>
    change Fin 4 at i
    change T.body (b f) i ∩ frontier (p.piece R.split (R.owner (R.leaf f))) ⊆
      ((T.hex (b f) i).face 4).body ∪ ((T.hex (b f) i).face 5).body
    rw [T.trace]
    split
    · subst i
      rw [T.first_face]
      exact subset_union_left
    split
    · subst i
      rw [T.last_face]
      exact subset_union_right
    exact empty_subset _
  | tetra k a P B _ cell =>
    rw [cell]
    exact P.hex_trace.subset
  | idle u B num =>
    have := i.isLt
    omega

theorem ends_contact (i j : Fin B.size) (ne : i ≠ j) :
    (B.hex i).cell.body ∩ (B.hex j).cell.body ⊆
      ((B.hex i).face 4).body ∪ ((B.hex i).face 5).body := by
  cases h with
  | pyramid f T =>
    change Fin 4 at i j
    change T.body (b f) i ∩ T.body (b f) j ⊆
      ((T.hex (b f) i).face 4).body ∪ ((T.hex (b f) i).face 5).body
    by_cases gap : i.val + 1 < j.val ∨ j.val + 1 < i.val
    · rw [disjoint_iff_inter_eq_empty.mp (T.apart (b f) gap)]
      exact empty_subset _
    rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by omega) with h|h
    · rw [(T.next_faces (b f) h).1]
      exact subset_union_right
    · rw [inter_comm,(T.next_faces (b f) h).2]
      exact subset_union_left
  | tetra k a P B num _ =>
    exact (ne (Fin.ext (by omega))).elim
  | idle u B num =>
    have := i.isLt
    omega

theorem sides_rest (i : Fin B.size) (f : Fin 6) (h4 : f ≠ 4) (h5 : f ≠ 5) :
    ((B.hex i).face f).body ⊆ B.rest :=
  B.lateral_rest i f (h.ends_boundary i) (h.ends_contact i) h4 h5

theorem sides_frontier (i : Fin B.size) (f : Fin 6) (h4 : f ≠ 4) (h5 : f ≠ 5) :
    ((B.hex i).face f).body ⊆ frontier B.rest :=
  B.lateral_frontier i f (h.ends_boundary i) (h.ends_contact i) h4 h5

#print axioms ends_boundary
#print axioms ends_contact
#print axioms sides_rest
#print axioms sides_frontier

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Placed
