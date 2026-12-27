import RestBudget

/-!
# Tetrahedra and frusta as regions for further subdivision

Each closed remainder is replaced by its own tetrahedra. The frusta are
kept whole. Interior points distinguish all these regions, even when the
traces of two subdivisions on their common boundary differ. A compatible
refinement must supply the interface data used by the assembly theorem.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {K : Set X} {F q T U k : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

namespace Peaks.Retained.RouteMarks.Openings.Channels
variable {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} (N : O.Channels b)

abbrev Mixed (n : p.Part R.split → ℕ) := (Σ u, Fin (n u)) ⊕ N.Index

theorem mixed_count (n : p.Part R.split → ℕ) :
    Nat.card (N.Mixed n) = Nat.card (Σ u, Fin (n u)) + Nat.card N.Index :=
  Nat.card_sum

variable {n : p.Part R.split → ℕ} (C : ∀ u, TetCover (n u) (N.batch u).rest)

def mixed : N.Mixed n → Set X :=
  Sum.elim (fun i => Tet ((C i.1).v i.2)) (fun j => (N.solid j).cell.body)

theorem mixed_cover (x : X) : x ∈ K ↔ ∃ i, x ∈ N.mixed C i := by
  refine (Set.ext_iff.mp (N.cover_tets C) x).trans ?_
  rw [mem_union,N.support_iff,mem_iUnion]
  constructor
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨.inr i,hi⟩
    · exact ⟨.inl i,hi⟩
  · rintro ⟨i|i,hi⟩
    · exact Or.inr ⟨i,hi⟩
    · exact Or.inl ⟨i,hi⟩

theorem mixed_private (i : N.Mixed n) (x : X) (hx : x ∈ interior (N.mixed C i))
    (j : N.Mixed n) (hy : x ∈ N.mixed C j) : j = i := by
  rcases i with ⟨u,i⟩|i <;> rcases j with ⟨v,j⟩|j
  · have same : v = u := Sum.inl.inj (N.region_private (.inl u) x
      (interior_mono ((C u).subset i) hx) (.inl v) ((C v).subset j hy))
    subst v
    have eq : i = j := by
      by_contra ne
      exact CenterSplit.away ((C u).meet i j) ((C u).meet j i)
        (fun e => ne ((C u).unique e)) hx hy
    subst j
    rfl
  · exact (Sum.inr_ne_inl (N.region_private (.inl u) x
      (interior_mono ((C u).subset i) hx) (.inr j) hy)).elim
  · exact (Sum.inl_ne_inr (N.region_private (.inr i) x hx
      (.inl v) ((C v).subset j hy))).elim
  · exact congrArg Sum.inr (Sum.inr.inj (N.region_private (.inr i) x hx (.inr j) hy))

theorem mixed_compact (i : N.Mixed n) : IsCompact (N.mixed C i) := by
  rcases i with ⟨u,i⟩|i
  · exact (finite_range ((C u).v i)).isCompact_convexHull
  · exact Projection.cell_compact (N.solid i).cell

theorem mixed_convex (i : N.Mixed n) : Convex ℝ (N.mixed C i) := by
  rcases i with ⟨u,i⟩|i
  · exact convex_convexHull ℝ _
  · exact (N.solid i).cell.convex

theorem mixed_full (i : N.Mixed n) : (interior (N.mixed C i)).Nonempty := by
  rcases i with ⟨u,i⟩|i
  · exact ⟨_,CenterSplit.center_mem ((C u).rank i)⟩
  · exact (N.solid i).full

theorem mixed_injective : Function.Injective (N.mixed C) := by
  intro i j eq
  obtain ⟨x,hx⟩ := N.mixed_full C i
  exact (N.mixed_private C i x hx j (eq.subset (interior_subset hx))).symm

theorem mixed_inter {i j : N.Mixed n} (ne : i ≠ j) :
    N.mixed C i ∩ N.mixed C j = frontier (N.mixed C i) ∩ frontier (N.mixed C j) := by
  refine Subset.antisymm ?_ (inter_subset_inter (N.mixed_compact C i).isClosed.frontier_subset
    (N.mixed_compact C j).isClosed.frontier_subset)
  rintro x ⟨hi,hj⟩
  exact ⟨⟨subset_closure hi,fun hx => ne (N.mixed_private C i x hx j hj).symm⟩,
    subset_closure hj,fun hx => ne (N.mixed_private C j x hx i hi)⟩

theorem refine_mixed (d : Domain K) (L : RegionRefinement Q (N.mixed C) k) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (L.Rational → M.Rational) ∧
      M.H ≤ Nat.card (N.Mixed n) * k :=
  L.complete d (N.mixed_cover C) (N.mixed_private C)

#print axioms Mixed
#print axioms mixed_count
#print axioms mixed
#print axioms mixed_cover
#print axioms mixed_private
#print axioms mixed_compact
#print axioms mixed_convex
#print axioms mixed_full
#print axioms mixed_injective
#print axioms mixed_inter
#print axioms refine_mixed
end Peaks.Retained.RouteMarks.Openings.Channels

namespace Routed
variable {t : Compatible Q diag T} (B : Routed t) {b : Fin F → Bool}
  (N : B.openings.Channels b)

theorem mixed_bound (n : B.Parent → ℕ) (small : ∀ u, n u ≤ 102)
    (tetra : ∀ u i, u.val.1 = .inr i → n u ≤ 26) :
    Nat.card (N.Mixed n) ≤ 509 * T := by
  rw [N.mixed_count]
  have rest := B.routes.rest_count n small tetra
  have parents : Nat.card (B.peaks.Part B.routes.split) ≤ 13 * T := B.parent_count
  have faces := t.face_bound
  have frusta := B.frustum_bound N
  omega

theorem mixed_budget (h : ReferenceTets) :
    ∃ n : B.Parent → ℕ, ∃ C : ∀ u, TetCover (n u) (N.batch u).rest,
      (∀ u, 0 < n u ∧ n u ≤ 102 ∧ (∀ i, u.val.1 = .inr i → n u ≤ 26)) ∧
      (∀ x, x ∈ K ↔ ∃ i, x ∈ N.mixed C i) ∧
      (∀ i x, x ∈ interior (N.mixed C i) → ∀ j, x ∈ N.mixed C j → j = i) ∧
      Nat.card (N.Mixed n) ≤ 509 * T := by
  obtain ⟨n,localSize,⟨C⟩,total⟩ := B.rest_budget N h
  refine ⟨n,C,localSize,N.mixed_cover C,N.mixed_private C,?_⟩
  rw [N.mixed_count]
  exact (Nat.add_le_add total (B.frustum_bound N)).trans (le_of_eq (by ring))

#print axioms mixed_bound
#print axioms mixed_budget
end Routed
end PolyHex.Prescribed
