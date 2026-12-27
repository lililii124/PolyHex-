import Along
import UnitedRest

/-!
# Contacts of the global remainder with the installed frusta

Restriction of the global remainder to a parent recovers its local
remainder. Thus every contact with a frustum has a witness in that
parent's tetrahedral cover. The common face property transfers the
segment test from this witness to any incident tetrahedron.
-/
namespace PolyHex
open Set Cubical Prescribed

/-- It suffices to check the cells of a subcover containing all contact points. -/
theorem TetCover.Along.of_subcover {n m : ℕ} {P S B : Set X}
    {C : TetCover n P} {D : TetCover m S} (h : D.Along B)
    (cells : ∀ a, ∃ j, Tet (C.v j) = Tet (D.v a)) (sub : P ∩ B ⊆ S) : C.Along B := by
  intro i
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz line
  obtain ⟨a,ha⟩ := mem_iUnion.mp (D.cover.symm.subset (sub ⟨C.subset i hz.1,hz.2⟩))
  obtain ⟨j,eq⟩ := cells a
  have meet := C.meet i j
  rw [eq] at meet
  obtain ⟨xa,ya⟩ := meet.2 hx hy ⟨hz.1,ha⟩ line
  obtain ⟨xb,yb⟩ := (h a).2 xa.2 ya.2 ⟨ha,hz.2⟩ line
  exact ⟨⟨hx,xb.2⟩,⟨hy,yb.2⟩⟩

#print axioms TetCover.Along.of_subcover

namespace Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)

theorem rest_piece (u : p.Part R.split) :
    closure (interior K \ N.support) ∩ p.piece R.split u = (N.batch u).rest := by
  rw [← N.rest_union]
  refine Subset.antisymm ?_ (subset_inter (subset_iUnion (fun v => (N.batch v).rest) u)
    (N.batch u).rest_sub)
  rintro x ⟨hx,hu⟩
  obtain ⟨v,hv⟩ := mem_iUnion.mp hx
  by_cases eq : u = v
  · exact eq.symm ▸ hv
  by_contra miss
  obtain ⟨W,w,inside⟩ :=
    (N.placed u).missing_window eq hu ((N.batch v).rest_sub hv) miss
  exact disjoint_left.mp ((N.batch v).miss_window (O.window_symm w)) inside hv

theorem rest_inter_solid (j : N.Index) :
    closure (interior K \ N.support) ∩ (N.solid j).cell.body =
      (N.batch j.1).rest ∩ (N.solid j).cell.body := by
  rw [← N.rest_piece j.1,inter_assoc,inter_eq_self_of_subset_right (N.inside j)]

theorem rest_lateral (j : N.Index) :
    closure (interior K \ N.support) ∩ (N.solid j).cell.body = (N.batch j.1).lateral j.2 :=
  (N.rest_inter_solid j).trans ((N.placed j.1).lateral_eq j.2)

theorem united_along {n : p.Part R.split → ℕ} (C : ∀ u, TetCover (n u) (N.batch u).rest)
    (tr : ∀ u, O.Traced (N.batch u) (C u)) (keeps : ∀ u, (C u).Preserve (p.piece R.split u))
    (align : ∀ u j, (C u).Along ((N.batch u).hex j).cell.body) (j : N.Index) :
    (N.unitedRest C tr keeps).Along (N.solid j).cell.body := by
  refine (align j.1 j.2).of_subcover ?_ ((N.rest_inter_solid j).subset.trans inter_subset_left)
  intro a
  exact ⟨_,congrArg Tet (N.unitedRest_v C tr keeps j.1 a)⟩

#print axioms rest_piece
#print axioms rest_inter_solid
#print axioms rest_lateral
#print axioms united_along

end Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
end PolyHex
