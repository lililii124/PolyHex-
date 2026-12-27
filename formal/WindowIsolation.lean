import OpeningKeys
import CenterFill
import TriangleSides

/-!
# A closed opening belongs to exactly two parents

The two-sided argument for coarse cells applies also to each split
tetrahedron. Even a single point of the aperture in a third parent
would force the full triangle into it.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

open TriangleNeighbors
variable {t : Fin 3 → X}

theorem piece_neighbor_unique (p : Peaks r univ z) (split : p.Leftover → Prop) (ind : AffineIndependent ℝ t) (i j k : p.Part split)
    (subi : Tri t ⊆ p.piece split i) (subj : Tri t ⊆ p.piece split j)
    (subk : Tri t ⊆ p.piece split k) (ij : i ≠ j) (ik : i ≠ k) : j = k := by
  obtain ⟨L,c,nz,flat,span⟩ := plane ind
  let upper (a : p.Part split) := ∃ x ∈ interior (p.piece split a), c < L x
  let lower (a : p.Part split) := ∃ x ∈ interior (p.piece split a), -c < (-L) x
  have takes (a : p.Part split) : upper a ∨ lower a := by
    obtain ⟨x,hx,ne⟩ := FacetGeometry.off_plane isOpen_interior (p.piece_interior split a) nz (t 0)
    have m : t 0 ∈ Tri t := subset_convexHull ℝ _ (mem_range_self 0)
    rw [map_sub,flat _ m] at ne
    rcases lt_or_gt_of_ne (sub_ne_zero.mp ne) with h|h
    · exact Or.inr ⟨x,hx,neg_lt_neg h⟩
    · exact Or.inl ⟨x,hx,h⟩
  have eq_up {a b : p.Part split} (sa : Tri t ⊆ p.piece split a) (sb : Tri t ⊆ p.piece split b)
      (ha : upper a) (hb : upper b) : a = b := by
    obtain ⟨x,hx,hit⟩ := shared_interior sa sb (p.piece_convex split a) (p.piece_convex split b) (p.piece_meet split a b)
      flat span ha hb
    exact (p.piece_private split a x hx b hit).symm
  have negFlat (x) (hx : x ∈ Tri t) : (-L) x = -c := congrArg Neg.neg (flat x hx)
  have negSpan (x) (hx : (-L) x = -c) : x ∈ affineSpan ℝ (range t) :=
    span x (neg_injective hx)
  have eq_down {a b : p.Part split} (sa : Tri t ⊆ p.piece split a) (sb : Tri t ⊆ p.piece split b)
      (ha : lower a) (hb : lower b) : a = b := by
    obtain ⟨x,hx,hit⟩ := shared_interior sa sb (p.piece_convex split a) (p.piece_convex split b) (p.piece_meet split a b)
      negFlat negSpan ha hb
    exact (p.piece_private split a x hx b hit).symm
  rcases takes i with h|h
  · exact eq_down subj subk
      ((takes j).resolve_left (fun u => ij (eq_up subi subj h u)))
      ((takes k).resolve_left (fun u => ik (eq_up subi subk h u)))
  · exact eq_up subj subk
      ((takes j).resolve_right (fun u => ij (eq_down subi subj h u)))
      ((takes k).resolve_right (fun u => ik (eq_down subi subk h u)))

#print axioms piece_neighbor_unique

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)
variable {u v j : p.Part R.split} {W : Set X} {x : X}

theorem window_owner (a : O.Window u v W) (hx : x ∈ W)
    (hit : x ∈ p.piece R.split j) (ne : u ≠ j) : v = j := by
  have both := O.window_sub a hx
  have sub := O.window_forces a (p.piece_meet R.split u j) ⟨x,hx,both.1,hit⟩
  obtain ⟨t,ind,eq⟩ := O.window_triangle a
  exact p.piece_neighbor_unique R.split ind u v j
    (eq.subset.trans inter_subset_left) (eq.subset.trans inter_subset_right)
    (eq.subset.trans (sub.trans inter_subset_right)) (R.step_ne (O.window_step a)) ne

theorem window_parents (a : O.Window u v W) (hx : x ∈ W) (j : p.Part R.split) :
    x ∈ p.piece R.split j ↔ j = u ∨ j = v := by
  constructor
  · intro h
    by_cases e : j = u
    · exact Or.inl e
    · exact Or.inr (O.window_owner a hx h (Ne.symm e)).symm
  · rintro (rfl|rfl)
    · exact (O.window_sub a hx).1
    · exact (O.window_sub a hx).2

theorem window_base (a : O.Window u v W) (f : Fin F) (owner : R.owner (R.leaf f) = u) :
    Disjoint W (Q.quad f).body := by
  subst u
  have b : Facet (p.piece R.split (R.owner (R.leaf f))) (Q.quad f).body := by
    rw [R.owner_leaf,p.peak_piece]
    exact p.base_facet (mem_univ _)
  apply disjoint_left.mpr
  intro y hy hz
  have sub := O.window_forces a b.1.2.2.2 ⟨y,hy,hz⟩
  rw [(R.leaf_step f v).mp (O.window_step a),R.crossing,R.face_leaf] at sub
  exact p.side_not_base (mem_univ f) _ sub

theorem window_skin (a : O.Window u v W) : Disjoint W (frontier K) := by
  apply disjoint_left.mpr
  intro y hy hz
  obtain ⟨f,hf⟩ := (Q.skin y).mp hz
  have mem : y ∈ p.piece R.split (R.owner (R.leaf f)) := by
    rw [R.owner_leaf,p.peak_piece]
    exact (p.base_facet (mem_univ f)).1.2.2.2.1 hf
  rcases (O.window_parents a hy _).mp mem with e|e
  · exact disjoint_left.mp (O.window_base a f e) hy hf
  · exact disjoint_left.mp (O.window_base (O.window_symm a) f e) hy hf

theorem window_interior (a : O.Window u v W) : W ⊆ interior K := by
  intro y hy
  have hk := p.piece_in R.split _ (O.window_sub a hy).1
  exact by_contra fun n => disjoint_left.mp (O.window_skin a) hy ⟨subset_closure hk,n⟩

#print axioms window_owner
#print axioms window_parents
#print axioms window_base
#print axioms window_skin
#print axioms window_interior

end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
