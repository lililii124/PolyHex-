import WeightedHalfSplit22
import WeightedHalfFill40

/-!
# Completion of any two-plus-two tetrahedron

The original four triangle prescriptions may be incompatible with both
exchanges. Two directly admissible children and two three-piece children
are glued using only their proved contact triangles. The interior point
and the shared face center can both be chosen rationally.
-/
namespace PolyHex.LocalSplit
open RealWeights Rational
open Prescribed (HexFilling RationalPoint)
noncomputable section

variable {p : PieceR} {v : Tet} {a b : Coeff}

theorem direct_exchanges (p : PieceR) :
    exchange (allocation22 p).direct0 ∧ exchange (allocation22 p).direct1 :=
  ⟨Or.inr ((ratio_iff _ _).mp (Weights.matched arithmetic (allocation22 p).direct0.e)),
   Or.inr ((ratio_iff _ _).mp (Weights.matched arithmetic (allocation22 p).direct1.e))⟩

theorem PieceRat.direct0 (h : PieceRat p) : PieceRat (allocation22 p).direct0 :=
  ⟨⟨Scalar.one,h.overG.1⟩,h.g,⟨Scalar.one,Scalar.one⟩,⟨Scalar.one,h.overG.1⟩⟩

theorem PieceRat.direct1 (h : PieceRat p) : PieceRat (allocation22 p).direct1 :=
  ⟨⟨Scalar.one,h.overG.2⟩,h.g,⟨Scalar.one,Scalar.one⟩,⟨Scalar.one,h.overG.2⟩⟩

theorem PieceRat.side0 (h : PieceRat p) : Data31Rat (allocation22 p).side0 := by
  constructor
  · intro i
    fin_cases i
    · exact h.direct0.e
    · exact h.direct1.e
    · exact h.e
  · intro i
    fin_cases i
    · exact Scalar.one
    · exact Scalar.one
    · exact h.overE.1
  · intro i
    fin_cases i <;> exact Scalar.one

theorem PieceRat.side1 (h : PieceRat p) : Data31Rat (allocation22 p).side1 := by
  constructor
  · exact h.side0.edges
  · intro i
    fin_cases i
    · exact Scalar.one
    · exact Scalar.one
    · exact h.overE.2
  · exact h.side0.atD

abbrev Child22 (v : Tet) (a : Coeff) (n : ℕ) (i : Fin 4) :=
  HexFilling (hull (two.tet v a i)) (Fin (count22 n i))

def collect22 {n : ℕ} (d₀ : Child22 v a n 0) (d₁ : Child22 v a n 1)
    (s₀ : Child22 v a n 2) (s₁ : Child22 v a n 3) : ∀ i, Child22 v a n i
  | 0 => d₀
  | 1 => d₁
  | 2 => s₀
  | 3 => s₁

theorem fill22_at (hv : AffineIndependent ℝ v) (ha : Inside a) (hb : FaceCenter b)
    (p : PieceR) : ∃ H : HexFilling (hull v) (Fin 688), Prescribes H v p ∧
      ((∀ i, RationalPoint (v i)) → Coords a → Coords b → PieceRat p → H.Rational) := by
  have ind (i) := two.independent hv ha.simplex i (ha.positive _)
  obtain ⟨d₀,dsk₀,dr₀⟩ := exchange_fill (ind 0) _ (direct_exchanges p).1
  obtain ⟨d₁,dsk₁,dr₁⟩ := exchange_fill (ind 1) _ (direct_exchanges p).2
  obtain ⟨s₀,ssk₀,sr₀⟩ := fill31 (ind 2) hb (allocation22 p).side0
  obtain ⟨s₁,ssk₁,sr₁⟩ := fill31 (ind 3) hb (allocation22 p).side1
  let L := collect22 (v:=v) (a:=a) (n:=86) d₀ d₁ s₀ s₁
  have sk : Branch22 v a b p L := ⟨dsk₀,dsk₁,ssk₀,ssk₁⟩
  obtain ⟨H,hs,hr,_⟩ := join22_numbered (n:=86) L sk hv ha hb
  refine ⟨H,hs,fun rv ra rb rp => hr.mpr ?_⟩
  intro i
  fin_cases i
  · exact dr₀ (two.tet_rat rv ra 0) rp.direct0
  · exact dr₁ (two.tet_rat rv ra 1) rp.direct1
  · exact sr₀ (two.tet_rat rv ra 2) rb rp.side0
  · exact sr₁ (two.tet_rat rv ra 3) rb rp.side1

def centerCoefficients : Coeff := fun _ => 1/4

theorem centerCoefficients_inside : Inside centerCoefficients := by
  refine ⟨⟨fun _ => by norm_num [centerCoefficients],?_⟩,fun _ => by norm_num [centerCoefficients]⟩
  rw [Fin.sum_univ_four]
  norm_num [centerCoefficients]

theorem centerCoefficients_rat : Coords centerCoefficients :=
  fun _ => ⟨1/4,by norm_num [centerCoefficients]⟩

theorem fill22 (hv : AffineIndependent ℝ v) (p : PieceR) :
    ∃ H : HexFilling (hull v) (Fin 688), Prescribes H v p ∧
      ((∀ i, RationalPoint (v i)) → PieceRat p → H.Rational) := by
  obtain ⟨H,sk,rat⟩ := fill22_at hv centerCoefficients_inside faceCoefficients_center p
  exact ⟨H,sk,fun rv => rat rv centerCoefficients_rat faceCoefficients_rat⟩

#print axioms direct_exchanges
#print axioms PieceRat.direct0
#print axioms PieceRat.direct1
#print axioms PieceRat.side0
#print axioms PieceRat.side1
#print axioms collect22
#print axioms fill22_at
#print axioms centerCoefficients_inside
#print axioms centerCoefficients_rat
#print axioms fill22
end
end PolyHex.LocalSplit
