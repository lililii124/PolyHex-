import WeightedHalfSplit31
import ExchangeFill

/-!
# Completion for a three-plus-one tetrahedron

All the endpoint and singleton weights on the exterior are supplied
independently. The three ratios used in the interior are rational
whenever those exterior data are rational.
-/
namespace PolyHex.LocalSplit
open Set RealWeights Rational
open Prescribed (HexFilling RationalPoint)
open Weights (Triangle Pair)
noncomputable section

structure Data31Rat (p : DataR) : Prop where
  edges : ∀ i, PairRat (pick p.edges i)
  atB : ∀ i, Scalar (pick p.atB i).val
  atD : ∀ i, Scalar (pick p.atD i).val

variable {p : DataR} {v : Tet} {a : Coeff}

theorem Data31Rat.inner (h : Data31Rat p) (i : Fin 3) : Scalar (interiorWeight p i).val := by
  fin_cases i
  · exact (h.edges 1).1.div (h.edges 1).2
  · exact (h.edges 2).1.div (h.edges 2).2
  · exact Scalar.one

theorem Data31Rat.piece (h : Data31Rat p) (r : Fin 3) : PieceRat (allocation p r) :=
  ⟨h.edges r,⟨h.atB 0,h.atD 0⟩,⟨h.atB r,h.atD r⟩,
    ⟨h.inner (major r 0),h.inner (major r 1)⟩⟩

theorem fill31 (hv : AffineIndependent ℝ v) (ha : FaceCenter a) (p : DataR) :
    ∃ H : HexFilling (hull v) (Fin 258), Skin31 H v a p ∧
      ((∀ i, RationalPoint (v i)) → Coords a → Data31Rat p → H.Rational) := by
  choose L sk rat using fun i => exchange_fill
    (three.independent hv ha.simplex i (pos ha i)) (allocation p i) (child_exchange p i)
  obtain ⟨H,hs,hr,_⟩ := join31_numbered L sk hv ha
  exact ⟨H,hs,fun rv ra rp => hr.mpr (fun i =>
    rat i (three.tet_rat rv ra i) (rp.piece i))⟩

def faceCoefficients : Coeff := ![1/3,1/3,1/3,0]

theorem faceCoefficients_center : FaceCenter faceCoefficients := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    fin_cases i <;> norm_num [faceCoefficients]
  · rw [Fin.sum_univ_four]
    norm_num [faceCoefficients]
  · intro i
    fin_cases i <;> norm_num [faceCoefficients] <;> decide

theorem faceCoefficients_rat : Coords faceCoefficients := by
  have third : Scalar (1/3) := ⟨1/3,by norm_num⟩
  intro i
  fin_cases i <;> first | exact third | exact Scalar.zero

theorem fill31_centroid (hv : AffineIndependent ℝ v) (p : DataR) :
    ∃ H : HexFilling (hull v) (Fin 258), Skin31 H v faceCoefficients p ∧
      ((∀ i, RationalPoint (v i)) → Data31Rat p → H.Rational) := by
  obtain ⟨H,sk,rat⟩ := fill31 hv faceCoefficients_center p
  exact ⟨H,sk,fun rv => rat rv faceCoefficients_rat⟩

#print axioms Data31Rat.inner
#print axioms Data31Rat.piece
#print axioms fill31
#print axioms faceCoefficients_center
#print axioms faceCoefficients_rat
#print axioms fill31_centroid
end
end PolyHex.LocalSplit
