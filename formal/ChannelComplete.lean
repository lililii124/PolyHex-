import ChannelFilling
import WeightedHalfSplit
import Residue

/-!
# Final assembly of the support and the closed remainder

A common facet through every interface point suffices to assemble the two
refinements. Their closed carriers determine which top cells contribute to
the sum. The facet table is recovered from the geometry after gluing.
-/
namespace PolyHex.Prescribed
open Set Cubical
noncomputable section
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

namespace HexFilling
variable {I J : Type} [Finite I] [Finite J]

theorem complete (L : HexFilling K I) (base : ∀ f, L.HasFacet (Q.quad f).body) :
    ∃ M : Output Q, M.H = Nat.card I ∧ (M.Rational ↔ L.Rational) := by
  let e := (Finite.equivFin I).symm
  let T := L.reindex e
  let G : Geometric Q (Nat.card I) := {
    mesh := T.mesh
    regular := T.regular
    side := fun a => (T.block a.1).face a.2
    labels := ⟨fun i => (T.block i).distinct,fun i => (T.block i).listed⟩
    caps := by
      intro f
      obtain ⟨i,hi⟩ := (L.reindex_facet e _).mpr (base f)
      exact ⟨i,hi.1.2.2.2⟩ }
  obtain ⟨M,h,r,_⟩ := G.complete
  exact ⟨M,h,r.trans (L.reindex_rat e)⟩

theorem complete_union {A B : Set X} (L : HexFilling A I) (R : HexFilling B J)
    (cov : K = A ∪ B) (sep : Disjoint (interior A) B) (rev : Disjoint A (interior B))
    (base : ∀ f, L.HasFacet (Q.quad f).body) (common : LocalSplit.Common L R (A ∩ B)) :
    ∃ M : Output Q, M.H = Nat.card I + Nat.card J ∧ (L.Rational → R.Rational → M.Rational) := by
  let P : Bool → Set X := fun b => cond b B A
  let D : Bool → Type := fun b => cond b J I
  let U : ∀ b, HexFilling (P b) (D b) := by
    intro b
    cases b
    · exact L
    · exact R
  have cover (x) : x ∈ K ↔ ∃ i, x ∈ P i := by
    rw [cov]
    constructor
    · rintro (h|h)
      · exact ⟨false,h⟩
      · exact ⟨true,h⟩
    · rintro ⟨(_|_),h⟩
      · exact Or.inl h
      · exact Or.inr h
  have priv (i) (x) (hx : x ∈ interior (P i)) (j) (hy : x ∈ P j) : j = i := by
    cases i <;> cases j
    · rfl
    · exact (disjoint_left.mp sep hx hy).elim
    · exact (disjoint_left.mp rev hy hx).elim
    · rfl
  have agree : Agree U := by
    intro i j ne x hi hj
    cases i <;> cases j
    · exact (ne rfl).elim
    · obtain ⟨E,h,a,b⟩ := common x ⟨hi,hj⟩
      exact ⟨E,h,L.face_of_facet a,R.face_of_facet b⟩
    · obtain ⟨E,h,a,b⟩ := common x ⟨hj,hi⟩
      exact ⟨E,h,R.face_of_facet b,L.face_of_facet a⟩
    · exact (ne rfl).elim
  letI : ∀ b, Finite (D b) := by
    intro b
    cases b
    · exact ‹Finite I›
    · exact ‹Finite J›
  have card : Nat.card (Σ b, D b) = Nat.card I + Nat.card J := by
    have eq : Nat.card (Σ b, D b) = ∑ b, Nat.card (D b) := by
      letI : ∀ b, Fintype (D b) := fun b => Fintype.ofFinite _
      simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]
    rw [eq,Fintype.sum_bool]
    exact add_comm _ _
  let T := join U cover priv agree
  have keep (f) : T.HasFacet (Q.quad f).body :=
    (join_facet U cover priv agree).mpr ⟨false,base f⟩
  obtain ⟨M,h,r⟩ := T.complete keep
  refine ⟨M,h.trans card,fun l t => r.mpr ((join_rat U cover priv agree).mpr ?_)⟩
  intro b
  cases b
  · exact l
  · exact t

#print axioms complete
#print axioms complete_union
end HexFilling

namespace Peaks.Retained.RouteMarks.Openings.Channels
variable {U : ℕ} {diag : Fin F → Bool} {r : Compatible Q diag U}
  {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)
  {I J : Type} [Finite I] [Finite J]

theorem support_regular : closure (interior N.support) = N.support := by
  have eq : N.support = ⋃ i, (N.solid i).cell.body :=
    Set.ext fun x => (N.support_iff x).trans mem_iUnion.symm
  rw [eq]
  exact Residue.regular_union _ (fun i => (N.solid i).cell.closed)
    (fun i => (N.solid i).cell.convex) (fun i => (N.solid i).full)

theorem combine_fill (d : Domain K) (L : HexFilling N.support I)
    (Y : HexFilling (closure (interior K \ N.support)) J)
    (base : ∀ f, L.HasFacet (Q.quad f).body)
    (common : LocalSplit.Common L Y (N.support ∩ closure (interior K \ N.support))) :
    ∃ M : Output Q, M.H = Nat.card I + Nat.card J ∧ (L.Rational → Y.Rational → M.Rational) := by
  have cover := (Residue.cover d.solid N.compact.isClosed N.subset).trans (union_comm _ _)
  have miss : Disjoint N.support (interior (Residue.rest K N.support)) :=
    disjoint_left.mpr fun _ hx hy =>
      ((Residue.interior_eq d.compact.isClosed N.support_regular).subset hy).2 hx
  exact L.complete_union Y cover (Residue.misses K N.support).symm miss base common

#print axioms support_regular
#print axioms combine_fill
end Peaks.Retained.RouteMarks.Openings.Channels
end
end PolyHex.Prescribed
