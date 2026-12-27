import WeightedHalfSplit40
import WeightedHalfFill31

/-!
# Completion for four equal labels

All four exterior face centers are freely chosen in their open
triangles. The three newly introduced singleton weights are one.
-/
namespace PolyHex.LocalSplit
open RealWeights Rational
open Prescribed (HexFilling RationalPoint)
noncomputable section

structure Data40Rat (p : Data40R) : Prop where
  abc : ∀ i, PairRat (pick p.abc i)
  star : ∀ i, PairRat (edgeE p i)
  fan : ∀ i, Scalar (pick p.fanABC i).val
  others : ∀ i k, Scalar (pick (fans40 p i) k).val

variable {p : Data40R} {v : Tet} {a : Coeff} {b : Fin 3 → Coeff}

theorem Data40Rat.child (h : Data40Rat p) (r : Fin 3) :
    Data31Rat (allocation40 p (fun _ => arithmetic.one) r) := by
  rw [allocation40_eq]
  constructor
  · intro i
    fin_cases i
    · exact h.star (major r 0)
    · exact h.star (major r 1)
    · exact h.abc r
  · intro i
    fin_cases i
    · exact Scalar.one
    · exact Scalar.one
    · exact h.fan r
  · exact h.others r

theorem fill40 (hv : AffineIndependent ℝ v) (ha : FaceCenter a)
    (hb : ∀ i, FaceCenter (b i)) (p : Data40R) :
    ∃ H : HexFilling (hull v) (Fin 774), Skin40 H v a b p ∧
      ((∀ i, RationalPoint (v i)) → Coords a → (∀ i, Coords (b i)) →
        Data40Rat p → H.Rational) := by
  choose L sk rat using fun i => fill31
    (four.independent hv ha.simplex i (pos ha i)) (hb i)
    (allocation40 p (fun _ => arithmetic.one) i)
  obtain ⟨H,hs,hr,_⟩ := join40_numbered L sk hv ha
  exact ⟨H,hs,fun rv ra rb rp => hr.mpr (fun i =>
    rat i (four.tet_rat rv ra i) (rb i) (rp.child i))⟩

theorem fill40_centroid (hv : AffineIndependent ℝ v) (p : Data40R) :
    ∃ H : HexFilling (hull v) (Fin 774),
      Skin40 H v faceCoefficients (fun _ => faceCoefficients) p ∧
      ((∀ i, RationalPoint (v i)) → Data40Rat p → H.Rational) := by
  obtain ⟨H,sk,rat⟩ := fill40 hv faceCoefficients_center
    (b:=fun _ => faceCoefficients) (fun _ => faceCoefficients_center) p
  exact ⟨H,sk,fun rv => rat rv faceCoefficients_rat (fun _ => faceCoefficients_rat)⟩

#print axioms Data40Rat.child
#print axioms fill40
#print axioms fill40_centroid
end
end PolyHex.LocalSplit
