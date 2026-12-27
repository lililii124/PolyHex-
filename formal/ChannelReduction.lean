import RoutedReduction
import ChannelLinks
import ChannelCount
import ResidualInterfaces
import RegionRefinement

/-!
# From the input conditions to actual hexahedral channels

The mesh on the channel support and the partition into frusta and
closed remainders are unconditional. The last reduction takes a further
local refinement as a hypothesis. Its output covers the full domain.
-/
namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T k : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

namespace Routed
variable {t : Compatible Q diag T} (B : Routed t)

theorem install (b : Fin F → Bool) : Nonempty (B.openings.Channels b) :=
  B.openings.install b

variable {b : Fin F → Bool} (N : B.openings.Channels b)

theorem frustum_bound : Nat.card N.Index ≤ 19*T := N.bound t B.size

theorem region_bound : Nat.card N.Region ≤ 32*T := by
  rw [N.region_count]
  have h := B.parent_count
  have g := B.frustum_bound N
  change Nat.card B.Parent + Nat.card N.Index ≤ 32*T
  omega

theorem residual_interface {u v : B.Parent} (step : B.routes.Step u v) :
    ∃ C D, B.openings.Trace u v C ∧ B.openings.Trace v u D ∧
      C none = D none ∧ range C = range D ∧
      (N.batch u).rest ∩ (N.batch v).rest = (⋃ j : Fin 7, C (some j)) ∧
      (N.batch v).rest ∩ (N.batch u).rest = (⋃ j : Fin 7, D (some j)) ∧
      ∃ i j : N.Index, i.1 = u ∧ j.1 = v ∧ i ≠ j ∧
        Facet (N.solid i).cell.body (C none) ∧ Facet (N.solid j).cell.body (C none) ∧
        (N.solid i).cell.body ∩ (N.solid j).cell.body = C none := by
  obtain ⟨C,D,a,c,e,r,_⟩ := B.interface step
  exact ⟨C,D,a,c,e,r,N.rest_trace a,N.rest_trace c,N.paired_window ⟨C,a,rfl⟩⟩

theorem refine_regions (L : RegionRefinement Q N.region k) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (L.Rational → M.Rational) ∧ M.H ≤ 32*k*T := by
  obtain ⟨M,skin,rat,num⟩ := L.complete B.domain N.regions_cover N.region_private
  exact ⟨M,skin,rat,num.trans ((Nat.mul_le_mul_right k (B.region_bound N)).trans
    (le_of_eq (by ring)))⟩

end Routed

/-- Any compatible start and any sequence of turn choices give an actual
    mesh on a subset of K, with precisely the specified exterior facets.
    Components use shared facets as edges of the adjacency graph. -/
theorem channel_mesh (d : Domain K) (h : Conditions Q) (t : Compatible Q diag T)
    (b : Fin F → Bool) :
    ∃ B : Routed t, ∃ N : B.openings.Channels b,
      FacetGeometry.Regular N.mesh ∧ N.support ⊆ K ∧ frontier K ⊆ N.support ∧
      (∀ S, ((∃ i, Facet (N.solid i).cell.body S) ∧ S ⊆ frontier K) ↔
        ∃ f, S = (Q.quad f).body) ∧
      (∀ i j, Relation.ReflTransGen N.Link i j ↔ N.path i = N.path j) ∧
      Function.Surjective N.path ∧ 2 * Nat.card B.routes.track.Paths = F ∧
      Nat.card N.Index ≤ 19*T ∧ Nat.card N.Region ≤ 32*T ∧
      (∀ x, x ∈ K ↔ ∃ i, x ∈ N.region i) ∧
      ∀ u, let C := N.batch u
           interior C.rest = interior (B.body u) \ C.support ∧
           frontier C.rest = C.exterior ∪ C.sides ∧
           ∀ i, C.rest ∩ (C.hex i).cell.body = C.lateral i := by
  obtain ⟨B⟩ := routed_of_compatible d h t
  obtain ⟨N⟩ := B.install b
  exact ⟨B,N,N.regular,N.subset,N.skin,N.exact_skin,N.path_connected,N.path_surjective,
    B.paths,B.frustum_bound N,B.region_bound N,N.regions_cover,
    fun u => ⟨(N.batch u).rest_interior,(N.placed u).frontier_eq,(N.placed u).lateral_eq⟩⟩

theorem channel_start (d : Domain K) (Q : Grid K F q) (h : Conditions Q)
    (diag b : Fin F → Bool) :
    ∃ T, ∃ t : Compatible Q diag T, (Q.Rational → t.Rational) ∧
      ∃ B : Routed t, ∃ N : B.openings.Channels b,
        FacetGeometry.Regular N.mesh ∧ 2 * Nat.card B.routes.track.Paths = F ∧
        Nat.card N.Index ≤ 19*T ∧ Nat.card N.Region ≤ 32*T ∧
        (∀ x, x ∈ K ↔ ∃ i, x ∈ N.region i) := by
  obtain ⟨T,t,rat⟩ := fixed_boundary d Q diag
  obtain ⟨B,N,reg,_,_,_,_,_,paths,frusta,regions,cover,_⟩ := channel_mesh d h t b
  exact ⟨T,t,rat,B,N,reg,paths,frusta,regions,cover⟩

/-- Outstanding construction. The charts and the turn choices can be
    selected together with the refinements. In particular this condition
    does not require rational refinement of arbitrary irrational charts. -/
def FillChannels (k : ℕ) : Prop :=
  ∀ {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool},
    Domain K → Conditions Q → ∀ t : Compatible Q diag T,
      ∃ B : Routed t, ∃ b : Fin F → Bool, ∃ N : B.openings.Channels b,
        ∃ L : RegionRefinement Q N.region k, Q.Rational → t.Rational → L.Rational

theorem from_channels (fill : FillChannels k) (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (Q.Rational → t.Rational → M.Rational) ∧
      M.H ≤ 32*k*T := by
  obtain ⟨B,_,N,L,rat⟩ := fill d h t
  obtain ⟨M,skin,r,num⟩ := B.refine_regions N L
  exact ⟨M,skin,fun hq ht => r (rat hq ht),num⟩

theorem of_channels (fill : FillChannels k) : TheoremOne := by
  refine remaining.mpr ⟨?_,?_,32*k,?_⟩
  · intro K F q d Q h
    obtain ⟨_,t,_⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨M,_⟩ := from_channels fill d h t
    exact ⟨M⟩
  · intro K F q d Q h hq
    obtain ⟨_,t,rat⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨M,_,r,_⟩ := from_channels fill d h t
    exact ⟨M,r hq (rat hq)⟩
  · intro K F q T d Q h diag ht
    obtain ⟨t⟩ := ht
    obtain ⟨M,_,_,num⟩ := from_channels fill d h t
    exact ⟨M,num⟩

#print axioms Routed.install
#print axioms Routed.frustum_bound
#print axioms Routed.region_bound
#print axioms Routed.residual_interface
#print axioms Routed.refine_regions
#print axioms channel_mesh
#print axioms channel_start
#print axioms FillChannels
#print axioms from_channels
#print axioms of_channels

end PolyHex.Prescribed
