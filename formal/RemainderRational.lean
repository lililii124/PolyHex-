import RemainderMesh
import TraceRational

/-!
# Rational channels and a conforming rational mesh of the remainder

The prepared geometry, the charts, the frusta and the retained
tetrahedra are chosen together. Rationality survives the global
numbering of the remainder and leaves both size bounds unchanged.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

namespace Peaks.Retained.RouteMarks.Openings.Channels
variable {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b) {n : p.Part R.split → ℕ}
  (C : ∀ u, TetCover (n u) (N.batch u).rest)

theorem unitedRest_rational (tr : ∀ u, O.Traced (N.batch u) (C u))
    (keep : ∀ u, (C u).Preserve (p.piece R.split u)) (rat : ∀ u, (C u).Rational) :
    (N.unitedRest C tr keep).Rational := by
  intro i j
  obtain ⟨⟨u,k⟩,rfl⟩ := (Finite.equivFin (Σ u, Fin (n u))).surjective i
  rw [N.unitedRest_v]
  exact rat u k j

theorem mixed_rational (hn : N.Rational) (rat : ∀ u, (C u).Rational)
    (i : N.Mixed n) (x : X) (hx : x ∈ (N.mixed C i).extremePoints ℝ) : RationalPoint x := by
  rcases i with ⟨u,j⟩|j
  · change x ∈ (Tet ((C u).v j)).extremePoints ℝ at hx
    obtain ⟨k,rfl⟩ := extremePoints_convexHull_subset hx
    exact rat u j k
  · change x ∈ (N.solid j).cell.body.extremePoints ℝ at hx
    rw [(N.solid j).cell.vertices] at hx
    obtain ⟨k,rfl⟩ := hx
    exact hn j k

#print axioms unitedRest_rational
#print axioms mixed_rational
end Peaks.Retained.RouteMarks.Openings.Channels

namespace Routed
variable {t : Compatible Q diag T} (B : Routed t)

theorem tiled_rational (b : Fin F → Bool) (ha : B.frames.Rational) (hr : B.r.Rational) :
    ∃ N : B.openings.Channels b, ∃ n : B.Parent → ℕ,
      ∃ C : ∀ u, TetCover (n u) (N.batch u).rest,
        N.Rational ∧ (∀ u, (C u).Rational) ∧
        (∀ u, 0 < n u ∧ n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
        (∀ u, B.openings.Traced (N.batch u) (C u)) ∧
        (∀ u, (C u).Preserve (B.body u)) ∧
        (∀ u j, (C u).Along ((N.batch u).hex j).cell.body) ∧
        Nat.card (Σ u, Fin (n u)) ≤ 490 * T ∧ Nat.card (N.Mixed n) ≤ 509 * T := by
  obtain ⟨N,canon⟩ := B.openings.canonical_install b
  choose n C size rat tr keep along using
    fun u => (canon u).aligned_rational (N.placed u) ha hr
  have small := fun u => (size u).2.1
  have tetra := fun u => (size u).2.2
  refine ⟨N,n,C,N.rational ha hr,rat,size,tr,keep,along,?_,B.mixed_bound N n small tetra⟩
  apply (B.routes.rest_count n small tetra).trans
  have parents : Nat.card (B.peaks.Part B.routes.split) ≤ 13 * T := B.parent_count
  have faces := t.face_bound
  omega

#print axioms tiled_rational
end Routed

theorem mixed_partition_rational (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) (ht : t.Rational) (b : Fin F → Bool) :
    ∃ B : Routed t, ∃ N : B.openings.Channels b, ∃ n : B.Parent → ℕ,
      ∃ C : ∀ u, TetCover (n u) (N.batch u).rest,
        N.Rational ∧ (∀ u, (C u).Rational) ∧
        (∀ u, 0 < n u ∧ n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
        (∀ x, x ∈ K ↔ ∃ i, x ∈ N.mixed C i) ∧
        (∀ i x, x ∈ interior (N.mixed C i) → ∀ j, x ∈ N.mixed C j → j = i) ∧
        (∀ i, IsCompact (N.mixed C i) ∧ Convex ℝ (N.mixed C i) ∧
          (interior (N.mixed C i)).Nonempty ∧
          ∀ x ∈ (N.mixed C i).extremePoints ℝ, RationalPoint x) ∧
        Nat.card (N.Mixed n) ≤ 509 * T := by
  obtain ⟨B,ha,hr⟩ := routed_rational d h t ht
  obtain ⟨N,n,C,hn,rat,size,_,_,_,_,total⟩ := B.tiled_rational b ha hr
  exact ⟨B,N,n,C,hn,rat,size,N.mixed_cover C,N.mixed_private C,
    fun i => ⟨N.mixed_compact C i,N.mixed_convex C i,N.mixed_full C i,
      N.mixed_rational C hn rat i⟩,total⟩

theorem remainder_mesh_rational (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) (ht : t.Rational) (b : Fin F → Bool) :
    ∃ B : Routed t, ∃ N : B.openings.Channels b, ∃ m : ℕ,
      ∃ C : TetCover m (closure (interior K \ N.support)),
        B.frames.Rational ∧ B.r.Rational ∧ N.Rational ∧ C.Rational ∧
        FacetGeometry.Regular N.mesh ∧
        (∀ S, ((∃ i, Facet (N.solid i).cell.body S) ∧ S ⊆ frontier K) ↔
          ∃ f, S = (Q.quad f).body) ∧
        K = N.support ∪ (⋃ i, Tet (C.v i)) ∧
        (∀ j, C.Along (N.solid j).cell.body) ∧
        (∀ j, closure (interior K \ N.support) ∩ (N.solid j).cell.body =
          (N.batch j.1).lateral j.2) ∧
        m ≤ 490 * T ∧ Nat.card N.Index ≤ 19 * T ∧ m + Nat.card N.Index ≤ 509 * T := by
  obtain ⟨B,ha,hr⟩ := routed_rational d h t ht
  obtain ⟨N,n,L,hn,rat,_,tr,keep,along,num,total⟩ := B.tiled_rational b ha hr
  let C := N.unitedRest L tr keep
  rw [N.mixed_count] at total
  refine ⟨B,N,_,C,ha,hr,hn,N.unitedRest_rational L tr keep rat,N.regular,N.exact_skin,
    ?_,N.united_along L tr keep along,N.rest_lateral,num,B.frustum_bound N,total⟩
  rw [C.cover,← N.rest_union]
  exact N.cover

theorem remainder_start_rational (d : Domain K) (Q : Grid K F q) (h : Conditions Q)
    (hq : Q.Rational) (diag b : Fin F → Bool) :
    ∃ T, ∃ t : Compatible Q diag T, t.Rational ∧
      ∃ B : Routed t, ∃ N : B.openings.Channels b, ∃ m : ℕ,
        ∃ C : TetCover m (closure (interior K \ N.support)),
          N.Rational ∧ C.Rational ∧ K = N.support ∪ (⋃ i, Tet (C.v i)) ∧
          (∀ j, C.Along (N.solid j).cell.body) ∧
          m ≤ 490 * T ∧ Nat.card N.Index ≤ 19 * T ∧ m + Nat.card N.Index ≤ 509 * T := by
  obtain ⟨T,t,rat⟩ := fixed_boundary d Q diag
  obtain ⟨B,N,m,C,_,_,hn,hc,_,_,cover,along,_,size⟩ := remainder_mesh_rational d h t (rat hq) b
  exact ⟨T,t,rat hq,B,N,m,C,hn,hc,cover,along,size⟩

#print axioms mixed_partition_rational
#print axioms remainder_mesh_rational
#print axioms remainder_start_rational
end PolyHex.Prescribed
