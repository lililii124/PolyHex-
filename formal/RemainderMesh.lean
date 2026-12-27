import ReferenceAligned
import GlobalAlong
import MixedReduction

/-!
# Tetrahedralizing the entire closed remainder

The channel mesh preserves the original quadrangles. Its closed
remainder is a single conforming tetrahedral mesh, including across
different parents. The combined collection is a partition into convex
solids. A triangular contact need only be part of a frustum facet.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

namespace Routed
variable {t : Compatible Q diag T} (B : Routed t)

/-- Choose one common system of local covers that works for all contacts. -/
theorem tiled (b : Fin F → Bool) :
    ∃ N : B.openings.Channels b, ∃ n : B.Parent → ℕ,
      ∃ C : ∀ u, TetCover (n u) (N.batch u).rest,
        (∀ u, 0 < n u ∧ n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
        (∀ u, B.openings.Traced (N.batch u) (C u)) ∧
        (∀ u, (C u).Preserve (B.body u)) ∧
        (∀ u j, (C u).Along ((N.batch u).hex j).cell.body) ∧
        Nat.card (Σ u, Fin (n u)) ≤ 490 * T ∧ Nat.card (N.Mixed n) ≤ 509 * T := by
  obtain ⟨N,canon⟩ := B.openings.canonical_install b
  choose n C size tr keep along using
    fun u => (canon u).aligned (N.placed u) reference_aligned
  have small := fun u => (size u).2.1
  have tetra := fun u => (size u).2.2
  refine ⟨N,n,C,size,tr,keep,along,?_,B.mixed_bound N n small tetra⟩
  apply (B.routes.rest_count n small tetra).trans
  have parents : Nat.card (B.peaks.Part B.routes.split) ≤ 13 * T := B.parent_count
  have faces := t.face_bound
  omega

#print axioms tiled
end Routed

/-- The two families have disjoint interiors and one-sided face contacts.
The tetrahedral count excludes every temporary cone. -/
theorem remainder_mesh (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) (b : Fin F → Bool) :
    ∃ B : Routed t, ∃ N : B.openings.Channels b, ∃ m : ℕ,
      ∃ C : TetCover m (closure (interior K \ N.support)),
        FacetGeometry.Regular N.mesh ∧
        (∀ S, ((∃ i, Facet (N.solid i).cell.body S) ∧ S ⊆ frontier K) ↔
          ∃ f, S = (Q.quad f).body) ∧
        K = N.support ∪ (⋃ i, Tet (C.v i)) ∧
        (∀ j, C.Along (N.solid j).cell.body) ∧
        (∀ j, closure (interior K \ N.support) ∩ (N.solid j).cell.body =
          (N.batch j.1).lateral j.2) ∧
        m ≤ 490 * T ∧ Nat.card N.Index ≤ 19 * T ∧ m + Nat.card N.Index ≤ 509 * T := by
  obtain ⟨B⟩ := routed_of_compatible d h t
  obtain ⟨N,n,L,_,tr,keep,along,num,total⟩ := B.tiled b
  let C := N.unitedRest L tr keep
  rw [N.mixed_count] at total
  refine ⟨B,N,_,C,N.regular,N.exact_skin,?_,N.united_along L tr keep along,N.rest_lateral,
    num,B.frustum_bound N,total⟩
  rw [C.cover,← N.rest_union]
  exact N.cover

theorem remainder_start (d : Domain K) (Q : Grid K F q) (h : Conditions Q)
    (diag b : Fin F → Bool) :
    ∃ T, ∃ t : Compatible Q diag T, (Q.Rational → t.Rational) ∧
      ∃ B : Routed t, ∃ N : B.openings.Channels b, ∃ m : ℕ,
        ∃ C : TetCover m (closure (interior K \ N.support)),
          K = N.support ∪ (⋃ i, Tet (C.v i)) ∧
          (∀ j, C.Along (N.solid j).cell.body) ∧
          m ≤ 490 * T ∧ Nat.card N.Index ≤ 19 * T ∧ m + Nat.card N.Index ≤ 509 * T := by
  obtain ⟨T,t,rat⟩ := fixed_boundary d Q diag
  obtain ⟨B,N,m,C,_,_,cover,along,_,size⟩ := remainder_mesh d h t b
  exact ⟨T,t,rat,B,N,m,C,cover,along,size⟩

#print axioms remainder_mesh
#print axioms remainder_start
end PolyHex.Prescribed
