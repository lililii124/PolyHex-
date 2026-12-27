import MirrorBandAllocation
import ChannelMesh
import PlacedSides

/-!
# Isolation of the cut points

The proof includes nonconsecutive passages in different parents, even when
they share an edge or a vertex of the prescribed boundary.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)

theorem ends_only (i j : N.Index) (ne : i ≠ j) :
    (N.solid i).cell.body ∩ (N.solid j).cell.body ⊆
      ((N.solid i).face 4).body ∪ ((N.solid i).face 5).body := by
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  by_cases eq : u = v
  · subst v
    exact (N.placed u).ends_contact i j (fun h => ne (by rw [h]))
  · rintro x ⟨hi,hj⟩
    refine (N.placed u).ends_boundary i ⟨hi,subset_closure ((N.batch u).inside i hi),?_⟩
    exact fun h => eq (p.piece_private R.split u x h v ((N.batch v).inside j hj)).symm

theorem m_private (i j : N.Index) (ne : i ≠ j) (B : MirrorBand.Frustum)
    (body : MirrorBand.hull B.x B.y = (N.solid i).cell.body)
    (hx : B.cap false = ((N.solid i).face 4).body)
    (hy : B.cap true = ((N.solid i).face 5).body) (k : Fin 4) :
    B.m k ∉ (N.solid j).cell.body := by
  intro h
  rcases N.ends_only i j ne ⟨body.subset (B.m_mem k),h⟩ with h4|h5
  · exact B.m_off false k (hx.symm.subset h4)
  · exact B.m_off true k (hy.symm.subset h5)

#print axioms ends_only
#print axioms m_private
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
