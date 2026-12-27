import PyramidStep

/-!
# A potential for successive diagonal replacements

A tetrahedron with b boundary vertices has weight 2^(b-1), with
truncated subtraction. Removing a boundary endpoint and inserting an
interior apex can pay for two descendants when b is at least two.
The definition depends only on the closed body of the tetrahedron.
-/
namespace PolyHex.Prescribed
open Cubical Set
noncomputable section

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

def skinVertices (K E : Set X) := E.extremePoints ℝ ∩ frontier K

def tetWeight (K E : Set X) : ℕ := 2 ^ ((skinVertices K E).ncard - 1)

theorem tetra_skin (K : Set X) {w : Fin 4 → X} (h : AffineIndependent ℝ w) :
    skinVertices K (Tet w) = range w ∩ frontier K := by
  rw [skinVertices,Tet,FlagContact.simplex_vertices h]

theorem tetWeight_one (K E : Set X) : 1 ≤ tetWeight K E :=
  Nat.one_le_pow _ _ (by decide)

theorem tetWeight_eight (K : Set X) {w : Fin 4 → X} (h : AffineIndependent ℝ w) :
    tetWeight K (Tet w) ≤ 8 := by
  have size : (range w).ncard = 4 := by
    rw [← image_univ,ncard_image_of_injective _ h.injective,ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [tetWeight,tetra_skin K h]
  have le : (range w ∩ frontier K).ncard ≤ 4 :=
    (ncard_le_ncard inter_subset_left (finite_range w)).trans size.le
  exact Nat.pow_le_pow_right (n:=2) (i:=_ - 1) (j:=3) (by decide) (by omega)

namespace Compatible

def cost (t : Compatible Q diag T) : ℕ :=
  ∑ i, tetWeight K (Tet (t.vertices i))

theorem cost_low (t : Compatible Q diag T) : T ≤ t.cost := by
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tetWeight_one K (Tet (t.vertices i)))
  simpa only [cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] using b

theorem cost_high (t : Compatible Q diag T) : t.cost ≤ 8*T := by
  have b := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => tetWeight_eight K (t.independent i))
  simpa only [cost,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm T 8] using b

end Compatible

#print axioms tetra_skin
#print axioms tetWeight_one
#print axioms tetWeight_eight
#print axioms Compatible.cost_low
#print axioms Compatible.cost_high

end
end PolyHex.Prescribed
