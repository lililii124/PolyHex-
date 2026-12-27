import PiecePlacement

/-!
# Filling every admissible 2+2 tetrahedron

The second exchange direction permutes the opposite edges before
placement. This permutation leaves the physical tetrahedron unchanged.
-/
namespace PolyHex.LocalSplit
open Set RealWeights
open Prescribed (HexFilling RationalPoint)
noncomputable section

def rotate : Fin 4 ≃ Fin 4 where
  toFun := ![2,3,0,1]
  invFun := ![2,3,0,1]
  left_inv := (by decide : ∀ j : Fin 4, (![2,3,0,1] : Fin 4 → Fin 4)
    ((![2,3,0,1] : Fin 4 → Fin 4) j) = j)
  right_inv := (by decide : ∀ j : Fin 4, (![2,3,0,1] : Fin 4 → Fin 4)
    ((![2,3,0,1] : Fin 4 → Fin 4) j) = j)

def rotated (v : Tet) : Tet := v ∘ rotate
def other (p : PieceR) : PieceR := ⟨p.g,p.e,p.overG,p.overE⟩

theorem rotated_hull (v : Tet) : hull (rotated v) = hull v := by
  rw [hull,rotated,range_comp,rotate.surjective.range_eq,image_univ]
  rfl

theorem PieceRat.other {p} (h : PieceRat p) : PieceRat (LocalSplit.other p) :=
  ⟨h.g,h.e,h.overG,h.overE⟩

theorem rotated_skin {v : Tet} {p : PieceR} {K : Set Cubical.X} {I : Type}
    {L : HexFilling K I} (h : Prescribes L (rotated v) (other p)) : Prescribes L v p := by
  constructor
  · intro k
    fin_cases k
    · exact h.2 0
    · exact h.2 1
  · intro k
    fin_cases k
    · exact h.1 0
    · exact h.1 1

theorem exchange_fill {v : Tet} (hv : AffineIndependent ℝ v) (p : PieceR)
    (ex : exchange p) :
    ∃ L : HexFilling (hull v) (Fin 86), Prescribes L v p ∧
      ((∀ i, RationalPoint (v i)) → PieceRat p → L.Rational) := by
  rcases ex with h|h
  · exact ⟨placed hv p,placed_prescribes hv p h,placed_rat hv p⟩
  · rw [← rotated_hull v]
    have hv' : AffineIndependent ℝ (rotated v) := hv.comp_embedding rotate.toEmbedding
    exact ⟨placed hv' (other p),rotated_skin (placed_prescribes hv' (other p) h),
      fun rv rp => placed_rat hv' (other p) (fun i => rv (rotate i)) rp.other⟩

#print axioms rotate
#print axioms rotated_hull
#print axioms PieceRat.other
#print axioms rotated_skin
#print axioms exchange_fill
end
end PolyHex.LocalSplit
