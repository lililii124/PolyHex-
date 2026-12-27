import MirrorTetFill
import WeightedTriangle

/-!
# The four ordered mixed faces of the reflection tetrahedron

The first two faces have the edge ij and the other two have the
edge uv. The reflection swaps the first pair and preserves each
of the second pair. The two endpoints always have weight one.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

def sourceSlot : Fin 4 → Fin 3 → Fin 4 :=
  ![![2,0,1],![3,0,1],![0,2,3],![1,2,3]]

def source (k : Fin 4) : Fin 3 → X := vertices ∘ sourceSlot k

theorem source_zero : source 0 = ![u,i,j] := by funext a; fin_cases a <;> rfl
theorem source_one : source 1 = ![v,i,j] := by funext a; fin_cases a <;> rfl
theorem source_two : source 2 = ![i,u,v] := by funext a; fin_cases a <;> rfl
theorem source_three : source 3 = ![j,u,v] := by funext a; fin_cases a <;> rfl

theorem source_indep (k : Fin 4) : AffineIndependent ℝ (source k) :=
  indep.comp_embedding (⟨sourceSlot k,(by decide : ∀ k a b,
    sourceSlot k a = sourceSlot k b → a = b) k⟩ : Fin 3 ↪ Fin 4)

theorem source_rat (k : Fin 4) (a : Fin 3) : RationalPoint (source k a) :=
  rational (sourceSlot k a)

def factor : Fin 4 → Fin 3 := ![0,0,1,2]

def unitWeights (a : ℝ) : Fin 3 → ℝ := ![a,1,1]

theorem unitWeights_pos {a : ℝ} (ha : 0 < a) (t : Fin 3) : 0 < unitWeights a t := by
  fin_cases t
  · exact ha
  · exact one_pos
  · exact one_pos

theorem unitWeights_rat {a : ℝ} (ha : Rational.Scalar a) : Rational.Coords (unitWeights a) := by
  intro t
  fin_cases t
  · exact ha
  · exact Rational.Scalar.one
  · exact Rational.Scalar.one

theorem unit_halves (a : ℝ) (b : Bool) :
    WeightedTriangle.weights (unitWeights a) b = unitWeights a := by
  funext t
  cases b <;> fin_cases t <;> norm_num [WeightedTriangle.weights,WeightedTriangle.tip,unitWeights]

variable {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)

def sourceNet (k : Fin 4) : QuadNet (Tri (source k)) WeightedTriangle.Index :=
  WeightedTriangle.net (source_indep k) (unitWeights_pos (hs (factor k)))

theorem sourceNet_rat (rs : Rational.Coords s) (k : Fin 4) : (sourceNet hs k).Rational :=
  WeightedTriangle.net_rat _ _ (source_rat k) (unitWeights_rat (rs (factor k)))

def pieces : Fin 3 → Type := ![WeightedTriangle.Index,Fin 5,Fin 5]

def top : ∀ k, QuadNet (Tri (face k)) (pieces k) :=
  Fin.cases (WeightedTriangle.net (face_indep 0) (unitWeights_pos (hs 0)))
    (Fin.cases (WeightedHalf.net (face_indep 1) (unitWeights_pos (hs 1)))
      (Fin.cases (WeightedHalf.net (face_indep 2) (unitWeights_pos (hs 2))) (fun t => Fin.elim0 t)))

theorem top_zero (r : WeightedTriangle.Index) : (top hs 0).g r =
    (WeightedTriangle.net (face_indep 0) (unitWeights_pos (hs 0))).g r := rfl

theorem top_one (r : Fin 5) : (top hs 1).g r =
    (WeightedHalf.net (face_indep 1) (unitWeights_pos (hs 1))).g r := rfl

theorem top_two (r : Fin 5) : (top hs 2).g r =
    (WeightedHalf.net (face_indep 2) (unitWeights_pos (hs 2))).g r := rfl

theorem total : Nat.card (Σ k, pieces k) = 20 := by
  have hf : ∀ k, Finite (pieces k) := by
    intro k
    fin_cases k
    · exact inferInstanceAs (Finite WeightedTriangle.Index)
    · exact inferInstanceAs (Finite (Fin 5))
    · exact inferInstanceAs (Finite (Fin 5))
  letI : ∀ k, Fintype (pieces k) := fun k => Fintype.ofFinite (pieces k)
  rw [Nat.card_eq_fintype_card,Fintype.card_sigma,Fin.sum_univ_three]
  simp only [← Nat.card_eq_fintype_card]
  change Nat.card WeightedTriangle.Index + Nat.card (Fin 5) + Nat.card (Fin 5) = _
  rw [WeightedTriangle.card,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem top_rat (rs : Rational.Coords s) (k : Fin 3) : (top hs k).Rational := by
  fin_cases k
  · exact WeightedTriangle.net_rat (face_indep 0) (unitWeights_pos (hs 0)) (face_rational 0)
      (unitWeights_rat (rs 0))
  · exact WeightedHalf.net_rat (face_indep 1) (unitWeights_pos (hs 1)) (face_rational 1)
      (unitWeights_rat (rs 1))
  · exact WeightedHalf.net_rat (face_indep 2) (unitWeights_pos (hs 2)) (face_rational 2)
      (unitWeights_rat (rs 2))

#print axioms source_zero
#print axioms source_one
#print axioms source_two
#print axioms source_three
#print axioms source_indep
#print axioms source_rat
#print axioms unitWeights_pos
#print axioms unitWeights_rat
#print axioms unit_halves
#print axioms sourceNet
#print axioms sourceNet_rat
#print axioms top
#print axioms top_zero
#print axioms top_one
#print axioms top_two
#print axioms total
#print axioms top_rat
end
end PolyHex.MirrorTet
