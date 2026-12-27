import DualTree
import TreeParity

/-!
# Attach boundary pyramids and retain edges by parity

Indices are the actual geometric regions. At each pyramid the only incident
tree edge crosses the side chosen by the distinct-base-edge matching.
Every retained edge crosses a facet on both of its ends.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

open scoped Classical

namespace Rooted
variable (t : p.Rooted) (s : Q.Selection)

noncomputable def up : p.Index → p.Index :=
  Sum.elim (fun f => .inr (p.neighbor f (s.pick f))) (fun a => .inr (t.parent a))

noncomputable def level : p.Index → ℕ :=
  Sum.elim (fun f => t.depth (p.neighbor f (s.pick f)) + 1) t.depth

theorem up_fixed : t.up s (.inr t.root) = .inr t.root := congrArg Sum.inr t.fixed

theorem up_ne_leaf (i : p.Index) (f : Fin F) : t.up s i ≠ .inl f := by
  cases i <;> simp [up]

theorem up_decreases (i : p.Index) (h : i ≠ .inr t.root) :
    t.level s (t.up s i) + 1 = t.level s i := by
  rcases i with f|a
  · rfl
  · exact (t.descend a (fun eq => h (congrArg Sum.inr eq))).2

theorem up_facets (i : p.Index) (h : i ≠ .inr t.root) :
    Facet (p.region i) (p.region i ∩ p.region (t.up s i)) ∧
    Facet (p.region (t.up s i)) (p.region i ∩ p.region (t.up s i)) := by
  rcases i with f|a
  · obtain ⟨eq,fac⟩ := p.neighbor_spec f (s.pick f)
    change Facet (p.region (.inl f)) (p.region (.inl f) ∩ p.chunk _) ∧
      Facet (p.chunk _) (p.region (.inl f) ∩ p.chunk _)
    rw [eq]
    exact ⟨p.side_facet (mem_univ _) _,fac⟩
  · exact (t.descend a (fun eq => h (congrArg Sum.inr eq))).1

end Rooted

structure Retained (p : Peaks r univ z) (s : Q.Selection) where
  tree : p.Rooted
  keep : Set p.Index
  skip : Sum.inr tree.root ∉ keep
  parity : ∀ i : p.Index,
    Nat.card {j : p.Index // (j ∈ keep ∧ tree.up s j = i) ∨ (i ∈ keep ∧ tree.up s i = j)} % 2 =
      if i ∈ range (Sum.inl : Fin F → p.Index) then 1 else 0

theorem retain (p : Peaks r univ z) (s : Q.Selection) (d : Domain K) (even : F % 2 = 0) :
    Nonempty (p.Retained s) := by
  obtain ⟨t⟩ := p.spanning_tree d
  have num : Nat.card (range (Sum.inl : Fin F → p.Index)) % 2 = 0 := by
    rw [Nat.card_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    exact even
  obtain ⟨E,skip,h⟩ := TreeParity.select _ _ _ (t.up_fixed s) (t.up_decreases s) _ num
  refine ⟨t,E,skip,fun i => (h i).trans ?_⟩
  split <;> simp_all only [if_pos,if_neg]

namespace Retained
variable (R : p.Retained s)

def Link (i j : p.Index) :=
  (j ∈ R.keep ∧ R.tree.up s j = i) ∨ (i ∈ R.keep ∧ R.tree.up s i = j)

abbrev Next (i : p.Index) := {j : p.Index // R.Link i j}

theorem symm {i j} (h : R.Link i j) : R.Link j i := h.symm

theorem shorter {i} (h : i ∈ R.keep) :
    R.tree.level s (R.tree.up s i) + 1 = R.tree.level s i :=
  R.tree.up_decreases s i (fun e => R.skip (e ▸ h))

theorem lengths {i j} (h : R.Link i j) :
    R.tree.level s i ≠ R.tree.level s j := by
  rcases h with ⟨hj,rfl⟩|⟨hi,rfl⟩
  · exact Nat.ne_of_lt (Nat.lt_of_succ_le (R.shorter hj).le)
  · exact (Nat.ne_of_lt (Nat.lt_of_succ_le (R.shorter hi).le)).symm

theorem ne {i j} (h : R.Link i j) : i ≠ j :=
  fun eq => R.lengths h (congrArg _ eq)

theorem down {i j} (h : R.Link i j) (lt : R.tree.level s j < R.tree.level s i) :
    R.tree.up s i = j := by
  rcases h with ⟨hj,rfl⟩|⟨_,eq⟩
  · exact ((Nat.not_lt.mpr (Nat.le_of_succ_le (R.shorter hj).le)) lt).elim
  · exact eq

theorem facet {i j} (h : R.Link i j) : Facet (p.region i) (p.region i ∩ p.region j) := by
  rcases h with ⟨hj,rfl⟩|⟨hi,rfl⟩
  · rw [inter_comm]
    exact (R.tree.up_facets s j (fun e => R.skip (e ▸ hj))).2
  · exact (R.tree.up_facets s i (fun e => R.skip (e ▸ hi))).1

theorem leaf_count (f : Fin F) : Nat.card (R.Next (.inl f)) % 2 = 1 := by
  exact (R.parity (.inl f)).trans (if_pos (mem_range_self f))

theorem leaf_kept (f : Fin F) : Sum.inl f ∈ R.keep := by
  have pos : 0 < Nat.card (R.Next (.inl f)) := by
    have := R.leaf_count f
    omega
  obtain ⟨j,h⟩ := (Nat.card_pos_iff.mp pos).1
  exact (h.resolve_left (fun a => R.tree.up_ne_leaf s j f a.2)).1

theorem leaf_iff (f : Fin F) (j : p.Index) :
    R.Link (.inl f) j ↔ j = .inr (p.neighbor f (s.pick f)) := by
  constructor
  · intro h
    exact (h.resolve_left (fun a => R.tree.up_ne_leaf s j f a.2)).2.symm
  · rintro rfl
    exact Or.inr ⟨R.leaf_kept f,rfl⟩

theorem leaf_side (f : Fin F) {j} (h : R.Link (.inl f) j) :
    p.region (.inl f) ∩ p.region j = p.side f (s.pick f) := by
  rw [(R.leaf_iff _ _).mp h]
  exact (p.neighbor_spec f (s.pick f)).1

theorem degree_even (i : p.Leftover) : Nat.card (R.Next (.inr i)) % 2 = 0 := by
  exact (R.parity (.inr i)).trans (if_neg (by simp))

#print axioms symm
#print axioms lengths
#print axioms down
#print axioms facet
#print axioms leaf_kept
#print axioms leaf_iff
#print axioms leaf_side
#print axioms degree_even
end Retained

#print axioms Rooted.up_fixed
#print axioms Rooted.up_decreases
#print axioms Rooted.up_facets
#print axioms retain

end PolyHex.Prescribed.Peaks
