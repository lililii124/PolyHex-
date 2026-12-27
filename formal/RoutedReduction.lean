import CoarseReduction
import ParentCount
import CenterFill
import RouteConnected
import OpeningTraces

/-!
# From admissible input to marked routes and compatible openings

The construction of the routes is unconditional given the two input
conditions. The remaining hypothesis asks for actual compatible local
meshes on the parent cells, with a uniform budget per parent.
-/
namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T k : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- Geometry and markings produced before any frustum is filled.
    The rationality field concerns the prepared tetrahedralization.
    The chosen projective charts need not have rational coefficients. -/
structure Routed (t : Compatible Q diag T) where
  domain : Domain K
  marking : Marking Q
  selection : Q.Selection
  U : ℕ
  r : Compatible Q diag U
  rational : Q.Rational → t.Rational → r.Rational
  size : U ≤ 8*T + 2*F
  apex : Fin F → X
  peaks : Peaks r univ apex
  routes : peaks.Retained selection
  marks : routes.RouteMarks
  frames : routes.RouteFrames
  openings : marks.Openings frames

theorem routed_of_compatible (d : Domain K) (h : Conditions Q) (t : Compatible Q diag T) :
    Nonempty (Routed t) := by
  obtain ⟨even,⟨E⟩⟩ := (conditions_iff_marks d Q).mp h
  obtain ⟨s⟩ := Q.selection_exists
  obtain ⟨U,r,z,p,rat,num,_⟩ := prepare d t
  obtain ⟨R⟩ := p.retain s d even
  obtain ⟨M⟩ := R.route_marks
  obtain ⟨A⟩ := R.route_frames
  obtain ⟨O⟩ := M.openings_exist A
  exact ⟨⟨d,E,s,U,r,rat,num,z,p,R,M,A,O⟩⟩

theorem routed_start (d : Domain K) (Q : Grid K F q) (h : Conditions Q)
    (diag : Fin F → Bool) :
    ∃ T, ∃ t : Compatible Q diag T, (Q.Rational → t.Rational) ∧ Nonempty (Routed t) := by
  obtain ⟨T,t,rat⟩ := fixed_boundary d Q diag
  exact ⟨T,t,rat,routed_of_compatible d h t⟩

namespace Routed
variable {t : Compatible Q diag T} (B : Routed t)

abbrev Parent := B.peaks.Part B.routes.split
abbrev body := B.peaks.piece B.routes.split

theorem parent_count : Nat.card B.Parent ≤ 13*T :=
  B.routes.piece_budget t B.size

theorem exact_skin (S : Set X) :
    ((∃ i, Facet (B.body i) S) ∧ S ⊆ frontier K) ↔ ∃ f, S = (Q.quad f).body :=
  B.peaks.piece_skin B.routes.split S

theorem parents_rational (hq : Q.Rational) (ht : t.Rational) (i : B.Parent) :
    ∀ x ∈ (B.body i).extremePoints ℝ, RationalPoint x :=
  B.peaks.piece_rational _ hq (B.rational hq ht) i

theorem paths : 2 * Nat.card B.routes.track.Paths = F := B.routes.path_count

theorem unique_path {i} (used : ∃ S, B.routes.Uses i S) :
    ∃! P, B.routes.Visits P i := by
  obtain ⟨P,hP⟩ := (B.routes.used_iff i).mp used
  exact ⟨P,hP,fun _ h => B.routes.disjoint h hP⟩

theorem paired (f g : Fin F) :
    Relation.ReflTransGen B.routes.Step (B.peaks.part B.routes.split (.inl f) 0)
      (B.peaks.part B.routes.split (.inl g) 0) ↔ f = g ∨ f = B.routes.partner g :=
  B.routes.leaves_connected f g

theorem interface {i j} (h : B.routes.Step i j) :
    ∃ C D, B.openings.Trace i j C ∧ B.openings.Trace j i D ∧
      C none = D none ∧ range C = range D ∧
      (⋃ a, C a) = B.body i ∩ B.body j ∧ Function.Injective C ∧
      ∀ a b, a ≠ b → IsExtreme ℝ (C a) (C a ∩ C b) ∧ ¬ C a ⊆ C b := by
  obtain ⟨C,D,hC,hD,cap,all⟩ := B.openings.trace_both h
  exact ⟨C,D,hC,hD,cap,all,B.openings.trace_partition hC⟩

theorem assemble (blocks : B.peaks.PartsFilled B.routes.split k) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (Q.Rational → t.Rational → M.Rational) ∧
      M.H ≤ 13*k*T := by
  obtain ⟨M,skin,rat,num⟩ := blocks.complete_count B.domain
  refine ⟨M,skin,fun hq ht => rat hq (B.rational hq ht),?_⟩
  exact num.le.trans (blocks.count.trans
    ((Nat.mul_le_mul_right k B.parent_count).trans (le_of_eq (by ring))))

end Routed

/-- A sufficient construction still to be proved. The constant is uniform
    in the input geometry, the path lengths and the number of components
    of the boundary. The local construction may choose its own charts. -/
def FillRouted (k : ℕ) : Prop :=
  ∀ {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
    {t : Compatible Q diag T} (B : Routed t),
      Nonempty (B.peaks.PartsFilled B.routes.split k)

theorem from_routed (fill : FillRouted k) (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (Q.Rational → t.Rational → M.Rational) ∧
      M.H ≤ 13*k*T := by
  obtain ⟨B⟩ := routed_of_compatible d h t
  obtain ⟨b⟩ := fill B
  exact B.assemble b

theorem of_routed (fill : FillRouted k) : TheoremOne := by
  refine remaining.mpr ⟨?_,?_,13*k,?_⟩
  · intro K F q d Q h
    obtain ⟨_,_,_,⟨B⟩⟩ := routed_start d Q h (fun _ => false)
    obtain ⟨blocks⟩ := fill B
    obtain ⟨M,_⟩ := B.assemble blocks
    exact ⟨M⟩
  · intro K F q d Q h hq
    obtain ⟨_,_,rat,⟨B⟩⟩ := routed_start d Q h (fun _ => false)
    obtain ⟨blocks⟩ := fill B
    obtain ⟨M,_,hr,_⟩ := B.assemble blocks
    exact ⟨M,hr hq (rat hq)⟩
  · intro K F q T d Q h diag ht
    obtain ⟨t⟩ := ht
    obtain ⟨M,_,_,bound⟩ := from_routed fill d h t
    exact ⟨M,bound⟩

#print axioms Routed
#print axioms routed_of_compatible
#print axioms routed_start
#print axioms Routed.parent_count
#print axioms Routed.exact_skin
#print axioms Routed.parents_rational
#print axioms Routed.paths
#print axioms Routed.unique_path
#print axioms Routed.paired
#print axioms Routed.interface
#print axioms Routed.assemble
#print axioms FillRouted
#print axioms from_routed
#print axioms of_routed

end PolyHex.Prescribed
