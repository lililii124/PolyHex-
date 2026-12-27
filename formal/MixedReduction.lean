import MixedRegions

/-!
# Reduction to compatible refinements of tetrahedra and frusta

Reference covers provide the initial partition for every choice of
turns. The remaining construction can choose the charts, the turns and
the local covers together with their compatible hexahedral refinements.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {K : Set X} {F q T k : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem mixed_partition (ref : ReferenceTets) (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) (b : Fin F → Bool) :
    ∃ B : Routed t, ∃ N : B.openings.Channels b,
      ∃ n : B.Parent → ℕ, ∃ C : ∀ u, TetCover (n u) (N.batch u).rest,
        (∀ u, 0 < n u ∧ n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
        (∀ x, x ∈ K ↔ ∃ i, x ∈ N.mixed C i) ∧
        (∀ i x, x ∈ interior (N.mixed C i) → ∀ j, x ∈ N.mixed C j → j = i) ∧
        (∀ i, IsCompact (N.mixed C i) ∧ Convex ℝ (N.mixed C i) ∧
          (interior (N.mixed C i)).Nonempty) ∧
        Nat.card (N.Mixed n) ≤ 509 * T := by
  obtain ⟨B⟩ := routed_of_compatible d h t
  obtain ⟨N⟩ := B.install b
  obtain ⟨n,C,size,cover,priv,bound⟩ := B.mixed_budget N ref
  exact ⟨B,N,n,C,size,cover,priv,
    fun i => ⟨N.mixed_compact C i,N.mixed_convex C i,N.mixed_full C i⟩,bound⟩

theorem Routed.refine_mixed {t : Compatible Q diag T} (B : Routed t) {b : Fin F → Bool}
    (N : B.openings.Channels b) {n : B.Parent → ℕ}
    (size : ∀ u, n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26))
    (C : ∀ u, TetCover (n u) (N.batch u).rest)
    (L : RegionRefinement Q (N.mixed C) k) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (L.Rational → M.Rational) ∧ M.H ≤ 509*k*T := by
  obtain ⟨M,skin,rat,num⟩ := N.refine_mixed C B.domain L
  have total := B.mixed_bound N n (fun u => (size u).1) (fun u => (size u).2)
  exact ⟨M,skin,rat,num.trans ((Nat.mul_le_mul_right k total).trans (le_of_eq (by ring)))⟩

/-- A sufficient remaining construction. The uniform budget applies to
    each individual tetrahedron or frustum. The interface condition is
    imposed on the refined cells. -/
def FillMixed (k : ℕ) : Prop :=
  ∀ {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool},
    Domain K → Conditions Q → ∀ t : Compatible Q diag T,
      ∃ B : Routed t, ∃ b : Fin F → Bool, ∃ N : B.openings.Channels b,
        ∃ n : B.Parent → ℕ,
          (∀ u, n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
          ∃ C : ∀ u, TetCover (n u) (N.batch u).rest,
            ∃ L : RegionRefinement Q (N.mixed C) k, Q.Rational → t.Rational → L.Rational

theorem from_mixed (fill : FillMixed k) (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (Q.Rational → t.Rational → M.Rational) ∧
      M.H ≤ 509*k*T := by
  obtain ⟨B,_,N,_,size,C,L,rat⟩ := fill d h t
  obtain ⟨M,skin,transfer,num⟩ := B.refine_mixed N size C L
  exact ⟨M,skin,fun hq ht => transfer (rat hq ht),num⟩

theorem of_mixed (fill : FillMixed k) : TheoremOne := by
  refine remaining.mpr ⟨?_,?_,509*k,?_⟩
  · intro K F q d Q h
    obtain ⟨_,t,_⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨M,_⟩ := from_mixed fill d h t
    exact ⟨M⟩
  · intro K F q d Q h hq
    obtain ⟨_,t,rat⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨M,_,r,_⟩ := from_mixed fill d h t
    exact ⟨M,r hq (rat hq)⟩
  · intro K F q T d Q h diag ht
    obtain ⟨t⟩ := ht
    obtain ⟨M,_,_,num⟩ := from_mixed fill d h t
    exact ⟨M,num⟩

#print axioms mixed_partition
#print axioms Routed.refine_mixed
#print axioms FillMixed
#print axioms from_mixed
#print axioms of_mixed
end PolyHex.Prescribed
