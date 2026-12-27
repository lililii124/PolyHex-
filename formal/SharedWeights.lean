import MirrorBandFits
import MirrorBandContacts
import FaceRule

/-!
# One weight table on physical zero edges

Each lateral zero edge contains a cut point private to its frustum.
Thus the two ends and every singleton on such an edge can be evaluated
using the same table in every incident tetrahedron. No consistency
along an entire route, or between charts of different parents, is assumed.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)
variable (Y : N.Index → Frustum) (fit : ∀ i, (Y i).Fits (N.solid i))

def Owns (E : Set X) (i : N.Index) : Prop :=
  E ⊆ (N.solid i).cell.body ∧ ∃ k, (Y i).m k ∈ E

open scoped Classical in
def weight : TileRule.Weight := fun E x =>
  if h : ∃ i, N.Owns Y E i then (Y h.choose).alloc x else ⟨1,one_pos⟩

include fit in
theorem unique_owner {E} {i j} (a : N.Owns Y E i) (d : N.Owns Y E j) : i = j := by
  obtain ⟨k,hk⟩ := a.2
  by_contra ne
  exact N.m_private i j ne (Y i) (fit i).body (fit i).first (fit i).last k (d.1 hk)

include fit in
theorem weight_on {E} {i} (h : N.Owns Y E i) (x) : N.weight Y E x = (Y i).alloc x := by
  have a : ∃ j, N.Owns Y E j := ⟨i,h⟩
  rw [weight,dif_pos a,N.unique_owner Y fit a.choose_spec h]

theorem weight_rat (hy : ∀ i, (Y i).Rational) : TileRule.Rat (N.weight Y) := by
  intro E x
  unfold weight
  split
  · exact Frustum.alloc_rat _ (hy _) x
  · exact Rational.Scalar.one

include fit in
theorem owns_side (i : N.Index) (d j t) :
    N.Owns Y {(Y i).side d j t 1,(Y i).side d j t 2} i := by
  have sub (k) : (Y i).side d j t k ∈ (N.solid i).cell.body :=
    (fit i).body.subset ((Y i).side_mem d j t k)
  refine ⟨insert_subset_iff.mpr ⟨sub 1,singleton_subset_iff.mpr (sub 2)⟩,
    (TileCert.edgeColumns j).2,?_⟩
  cases t
  · exact mem_insert_of_mem _ (mem_singleton _)
  · exact mem_insert _ _

include fit in
theorem shared_side {I : Type} {S : Set X} {L : HexFilling S I}
    (i : N.Index) (d j t)
    (h : WeightedTriangle.Carried L ((Y i).side d j t)
      (fun k => ((Y i).alloc ((Y i).side d j t k)).val)) :
    TileRule.Mixed (N.weight Y) L ((Y i).side d j t 0) ((Y i).side d j t 1)
      ((Y i).side d j t 2) := by
  unfold TileRule.Mixed
  simp only [N.weight_on Y fit (N.owns_side Y fit i d j t)]
  let v := (Y i).side d j t
  have a : ![v 0,v 1,v 2] = v := by funext k; fin_cases k <;> rfl
  have c : ![((Y i).alloc (v 0)).val,((Y i).alloc (v 1)).val,((Y i).alloc (v 2)).val] =
      fun k => ((Y i).alloc (v k)).val := by funext k; fin_cases k <;> rfl
  rw [a,c]
  exact h

#print axioms Owns
#print axioms weight
#print axioms unique_owner
#print axioms weight_on
#print axioms weight_rat
#print axioms owns_side
#print axioms shared_side
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings.Channels
