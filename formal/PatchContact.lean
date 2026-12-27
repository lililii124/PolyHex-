import Refinement

/-!
# Extreme contacts with a replacement patch

The witness can depend on the point of contact. No uniform choice of
one common face containing every point of the intersection is needed.
-/

namespace PolyHex.Prescribed
open Cubical Set

theorem patch_exchange {C : Set X} {n : ℕ} {T : Fin n → Set X} (i : Fin n)
    (meet : ∀ i j, IsExtreme ℝ (T i) (T i ∩ T j))
    (witness : ∀ x ∈ T i ∩ C, ∃ j B, x ∈ B ∧ IsExtreme ℝ (T j) B ∧ IsExtreme ℝ C B) :
    IsExtreme ℝ (T i) (T i ∩ C) ∧ IsExtreme ℝ C (C ∩ T i) := by
  refine ⟨⟨Set.inter_subset_left, ?_⟩, ⟨Set.inter_subset_left, ?_⟩⟩
  · intro x hx y hy z hz seg
    obtain ⟨j,B,hB,tj,cB⟩ := witness z hz
    obtain ⟨xj,yj⟩ := (meet i j).2 hx hy ⟨hz.1,tj.1 hB⟩ seg
    obtain ⟨xb,yb⟩ := tj.2 xj.2 yj.2 hB seg
    exact ⟨⟨hx,cB.1 xb⟩,⟨hy,cB.1 yb⟩⟩
  · intro x hx y hy z hz seg
    obtain ⟨j,B,hB,tj,cB⟩ := witness z ⟨hz.2,hz.1⟩
    obtain ⟨xb,yb⟩ := cB.2 hx hy hB seg
    obtain ⟨xi,yi⟩ := (meet j i).2 (tj.1 xb) (tj.1 yb) ⟨tj.1 hB,hz.2⟩ seg
    exact ⟨⟨hx,xi.2⟩,⟨hy,yi.2⟩⟩

theorem patch_restrict {A B C : Set X} (f : IsExtreme ℝ A B)
    (ac : IsExtreme ℝ A (A ∩ C)) (ca : IsExtreme ℝ C (C ∩ A)) :
    IsExtreme ℝ B (B ∩ C) ∧ IsExtreme ℝ C (B ∩ C) := by
  refine ⟨⟨Set.inter_subset_left, ?_⟩, ⟨Set.inter_subset_right, ?_⟩⟩
  · intro x hx y hy z hz seg
    obtain ⟨xc,yc⟩ := ac.2 (f.1 hx) (f.1 hy) ⟨f.1 hz.1,hz.2⟩ seg
    exact ⟨⟨hx,xc.2⟩,⟨hy,yc.2⟩⟩
  · intro x hx y hy z hz seg
    obtain ⟨xa,ya⟩ := ca.2 hx hy ⟨hz.2,f.1 hz.1⟩ seg
    obtain ⟨xb,yb⟩ := f.2 xa.2 ya.2 hz.1 seg
    exact ⟨⟨xb,hx⟩,⟨yb,hy⟩⟩

#print axioms patch_exchange
#print axioms patch_restrict

end PolyHex.Prescribed
