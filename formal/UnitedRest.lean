import SelectedRest
import PreserveFaces
import MixedRegions

/-!
# A single tetrahedral cover of the closed remainder

At a selected interface the two covers agree on the triangles around
the opening. At any other interface the entire common face survives.
Numbering the disjoint sum of the local index sets preserves every
ordered vertex tuple and gives the exact number of global cells.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)

/-- The closed local remainders recover the global remainder, even
before choosing any tetrahedral covers. -/
theorem rest_union : (⋃ u, (N.batch u).rest) = closure (interior K \ N.support) := by
  refine Subset.antisymm (iUnion_subset ?_) (closure_minimal ?_
    (isClosed_iUnion_of_finite (fun u => (N.batch u).rest_closed)))
  · intro u
    have sub := (N.batch u).rest_sub.trans (p.piece_in R.split u)
    refine (N.batch u).rest_regular.symm.subset.trans (closure_mono ?_)
    intro x hx
    refine ⟨interior_mono sub hx,?_⟩
    intro hit
    obtain ⟨j,hj⟩ := (N.support_iff x).mp hit
    exact Sum.inr_ne_inl (N.region_private (.inl u) x hx (.inr j) hj)
  · rintro x ⟨hx,miss⟩
    exact (N.cover.subset (interior_subset hx)).resolve_left miss

variable {n : p.Part R.split → ℕ} (C : ∀ u, TetCover (n u) (N.batch u).rest)
  (tr : ∀ u, O.Traced (N.batch u) (C u)) (keeps : ∀ u, (C u).Preserve (p.piece R.split u))

include tr keeps in
theorem rest_meet {u v : p.Part R.split} (i : Fin (n u)) (j : Fin (n v)) :
    IsExtreme ℝ (Tet ((C u).v i)) (Tet ((C u).v i) ∩ Tet ((C v).v j)) := by
  by_cases same : u = v
  · subst v
    exact (C u).meet i j
  by_cases step : R.Step u v
  · exact N.traced_meet C tr step i j
  have eq := N.rest_untouched same step
  have cv := (p.piece_convex R.split u).inter (p.piece_convex R.split v)
  have rev := p.piece_meet R.split v u
  rw [inter_comm] at rev
  have left := keeps u _ cv (p.piece_meet R.split u v) (eq.symm.subset.trans inter_subset_left)
  have right := keeps v _ cv rev (eq.symm.subset.trans inter_subset_right)
  exact (C u).meet_of_shared (C v) (fun _ hx => ⟨_,eq.subset hx,left,right⟩) i j

include tr keeps in
theorem rest_contact {u v : p.Part R.split} (i : Fin (n u)) (j : Fin (n v)) :
    IsExtreme ℝ (Tet ((C u).v i)) (Tet ((C u).v i) ∩ Tet ((C v).v j)) ∧
    IsExtreme ℝ (Tet ((C v).v j)) (Tet ((C u).v i) ∩ Tet ((C v).v j)) := by
  refine ⟨N.rest_meet C tr keeps i j,?_⟩
  rw [inter_comm]
  exact N.rest_meet C tr keeps j i

noncomputable def united :
    TetCover (Nat.card (Σ u, Fin (n u))) (⋃ u, (N.batch u).rest) := by
  let e := (Finite.equivFin (Σ u, Fin (n u))).symm
  refine ⟨fun i => (C (e i).1).v (e i).2,fun i => (C (e i).1).rank (e i).2,
    fun i j => N.rest_meet C tr keeps (e i).2 (e j).2,?_,?_⟩
  · have inj : Function.Injective (fun a : Σ u, Fin (n u) => N.mixed C (.inl a)) :=
      fun _ _ h => Sum.inl.inj (N.mixed_injective C h)
    exact inj.comp e.injective
  · refine (e.surjective.iUnion_comp (fun a => Tet ((C a.1).v a.2))).trans ?_
    rw [iUnion_sigma]
    exact iUnion_congr (fun u => (C u).cover)

theorem united_v (u : p.Part R.split) (i : Fin (n u)) :
    (N.united C tr keeps).v (Finite.equivFin (Σ u, Fin (n u)) ⟨u,i⟩) = (C u).v i :=
  congrArg (fun a : Σ u, Fin (n u) => (C a.1).v a.2)
    ((Finite.equivFin (Σ u, Fin (n u))).symm_apply_apply ⟨u,i⟩)

noncomputable def unitedRest :
    TetCover (Nat.card (Σ u, Fin (n u))) (closure (interior K \ N.support)) :=
  let D := N.united C tr keeps
  ⟨D.v,D.rank,D.meet,D.unique,D.cover.trans N.rest_union⟩

theorem unitedRest_v (u : p.Part R.split) (i : Fin (n u)) :
    (N.unitedRest C tr keeps).v (Finite.equivFin (Σ u, Fin (n u)) ⟨u,i⟩) = (C u).v i :=
  N.united_v C tr keeps u i

#print axioms rest_union
#print axioms rest_meet
#print axioms rest_contact
#print axioms united
#print axioms united_v
#print axioms unitedRest
#print axioms unitedRest_v

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
