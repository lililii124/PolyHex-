import HullVertices
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Full flags suffice in dimension three

Remove all flags with at most three vertices simultaneously. The complement
of their finitely many hulls is dense. The remaining tetrahedra form a closed
union and therefore cover the entire solid, including all lower faces.
-/

namespace PolyHex.FlagPurity
open Cubical Prescribed Set HullVertices

variable {S : Set X} {n : ℕ} {A : Fin n → Set X}

def hull (A : Fin n → Set X) := convexHull ℝ (range (center ∘ A))

theorem finite_flags (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (n : ℕ) :
    {A : Fin n → Set X | Flag S A}.Finite := by
  have h := finite_faces hc cv hf
  exact (Finite.pi' (t:=fun _ : Fin n => {E | Convex ℝ E ∧ IsExtreme ℝ S E})
    (fun _ => h)).subset fun _ hA i => ⟨hA.convex i,hA.extreme i⟩

theorem thin (n : ℕ) (small : n < 3) (A : Fin (n+1) → Set X) :
    interior (hull A) = ∅ := by
  apply not_nonempty_iff_eq_empty.mp
  intro h
  have top := interior_convexHull_nonempty_iff_affineSpan_eq_top.mp h
  have k := finrank_vectorSpan_range_le ℝ (center ∘ A) (n:=n) (Fintype.card_fin _)
  rw [← direction_affineSpan,top,AffineSubspace.direction_top] at k
  simp [X] at k
  omega

private theorem avoid {α : Type} {s : Set α} (fin : s.Finite) (V : α → Set X)
    (cl : ∀ i, IsClosed (V i)) (ht : ∀ i, interior (V i) = ∅) :
    Dense (⋃ i ∈ s, V i)ᶜ := by
  classical
  refine fin.induction_on (C := fun t => Dense (⋃ i ∈ t, V i)ᶜ) ?_ ?_
  · simp
  · intro a s _ _ ih
    have d : Dense (V a)ᶜ := by
      rw [dense_iff_closure_eq,closure_compl,ht,compl_empty]
    rw [biUnion_insert,compl_union]
    exact d.inter_of_isOpen_left ih (cl a).isOpen_compl

def level (S : Set X) (n : ℕ) := ⋃ A ∈ {A : Fin n → Set X | Flag S A}, hull A

theorem level_closed (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (n : ℕ) : IsClosed (level S n) :=
  (finite_flags hc cv hf n).isClosed_biUnion fun A _ =>
    (finite_range (center ∘ A)).isCompact_convexHull.isClosed

theorem dense_other (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (n : ℕ) (small : n < 3) :
    Dense (level S (n+1))ᶜ :=
  avoid (finite_flags hc cv hf (n+1)) hull (fun A =>
    (finite_range (center ∘ A)).isCompact_convexHull.isClosed) (thin n small)

theorem keep_full (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (solid : S ⊆ closure (interior S))
    (covers : ∀ x ∈ S, ∃ n : ℕ, n ≤ 3 ∧ x ∈ level S (n+1)) :
    S ⊆ level S 4 := by
  have d := dense_other hc cv hf
  have o := level_closed hc cv hf
  have generic := (d 0 (by decide)).inter_of_isOpen_left
    ((d 1 (by decide)).inter_of_isOpen_left (d 2 (by decide)) (o _).isOpen_compl)
      (o _).isOpen_compl
  apply solid.trans
  apply closure_minimal _ (o 4)
  refine (generic.open_subset_closure_inter isOpen_interior).trans (closure_minimal ?_ (o 4))
  rintro x ⟨hx,h1,h2,h3⟩
  obtain ⟨n,bound,h⟩ := covers x (interior_subset hx)
  have cases' : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases cases' with rfl|rfl|rfl|rfl
  · exact (h1 h).elim
  · exact (h2 h).elim
  · exact (h3 h).elim
  · exact h

theorem point_in (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (a : Flag S A) (i) : center (A i) ∈ A i :=
  center_mem (face_compact hc cv hf (a.convex i) (a.extreme i))
    (a.convex i) (hf.subset (a.extreme i).extremePoints_subset_extremePoints) (a.nonempty i)

theorem contained (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (a : Flag S A) : hull A ⊆ S := by
  apply convexHull_min _ cv
  rintro _ ⟨i,rfl⟩
  exact (a.extreme i).1 (point_in hc cv hf a i)

theorem point_rational (hc : IsCompact S) (cv : Convex ℝ S)
    (hf : (S.extremePoints ℝ).Finite) (a : Flag S A)
    (rat : ∀ x ∈ S.extremePoints ℝ, RationalPoint x) (i) : RationalPoint (center (A i)) := by
  obtain ⟨v,hv,hvi⟩ := face_has_vertex hc cv hf (a.convex i) (a.extreme i) (a.nonempty i)
  have sub := (a.extreme i).extremePoints_subset_extremePoints
  have ve : v ∈ (A i).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (a.extreme i).1 ⟨hvi,hv⟩
  exact Center.rational (hf.subset sub) ⟨v,ve⟩ (fun x h => rat x (sub h))

#print axioms finite_flags
#print axioms thin
#print axioms level_closed
#print axioms dense_other
#print axioms keep_full
#print axioms point_in
#print axioms contained
#print axioms point_rational

end PolyHex.FlagPurity
