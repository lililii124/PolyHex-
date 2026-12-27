import WeightedHalfFill22
import FaceRule

/-!
# From shared physical weights to the three ordered local prescriptions

The same unordered pair of physical endpoints is used for its own
weights and for the weight of the singleton on each incident triangle.
-/
namespace PolyHex.TileRule
open Set Cubical LocalSplit
open Prescribed (HexFilling RationalPoint)
open RealWeights (Positive)
open Weights (Pair Triangle)
noncomputable section

abbrev Points := Fin 3 → X

def ends (w : Weight) (x y : X) : Pair Positive := ⟨w {x,y} x,w {x,y} y⟩

def sides (w : Weight) (t : Points) : Triangle (Pair Positive) :=
  ⟨ends w (t 0) (t 1),ends w (t 0) (t 2),ends w (t 1) (t 2)⟩

def singles (w : Weight) (t : Points) (s : X) : Triangle Positive :=
  ⟨w {t 0,t 1} s,w {t 0,t 2} s,w {t 1,t 2} s⟩

def top (v : Tet) : Points := fun i => v i.castSucc

def centerOf (t : Points) : X := center (t 0) (t 1) (t 2)

def atCenter (w : Weight) (t : Points) := singles w t (centerOf t)

def data22 (w : Weight) (v : Tet) : PieceR :=
  ⟨ends w (v 0) (v 1),ends w (v 2) (v 3),
    ⟨w {v 0,v 1} (v 2),w {v 0,v 1} (v 3)⟩,⟨w {v 2,v 3} (v 0),w {v 2,v 3} (v 1)⟩⟩

def data31 (w : Weight) (v : Tet) : DataR :=
  ⟨sides w (top v),singles w (top v) (v 3),atCenter w (top v)⟩

def data40 (w : Weight) (v : Tet) : Data40R :=
  ⟨sides w (top v),ends w (v 3) (v 0),ends w (v 3) (v 1),ends w (v 3) (v 2),
    atCenter w (top v),atCenter w (triple40 v 0),atCenter w (triple40 v 1),
    atCenter w (triple40 v 2)⟩

theorem center_eq (v : Tet) :
    StellarMap.evaluate v faceCoefficients = centerOf (top v) := by
  rw [StellarMap.evaluate_apply,Fin.sum_univ_four]
  change (1/3:ℝ) • v 0 + (1/3:ℝ) • v 1 + (1/3:ℝ) • v 2 + (0:ℝ) • v 3 =
    (1/3:ℝ) • (v 0 + v 1 + v 2)
  rw [zero_smul,add_zero,smul_add,smul_add]

theorem center40_eq (v : Tet) (i : Fin 3) :
    StellarMap.evaluate (four.tet v faceCoefficients i) faceCoefficients =
      centerOf (triple40 v i) := by
  rw [center_eq,slots40]
  rfl

theorem data40_sides (w : Weight) (v : Tet) (i : Fin 3) :
    edges40 (data40 w v) i = sides w (triple40 v i) := by
  fin_cases i <;> rfl

theorem data40_fans (w : Weight) (v : Tet) (i : Fin 3) :
    fans40 (data40 w v) i = atCenter w (triple40 v i) := by
  fin_cases i <;> rfl

variable {w : Weight}

theorem Rat.ends_rat (rw : Rat w) (x y : X) : PairRat (ends w x y) :=
  ⟨rw _ _,rw _ _⟩

theorem Rat.sides_rat (rw : Rat w) (t : Points) (i : Fin 3) : PairRat (pick (sides w t) i) := by
  fin_cases i
  · exact rw.ends_rat _ _
  · exact rw.ends_rat _ _
  · exact rw.ends_rat _ _

theorem Rat.singles_rat (rw : Rat w) (t : Points) (s : X) (i : Fin 3) :
    Rational.Scalar (pick (singles w t s) i).val := by
  fin_cases i <;> exact rw _ _

theorem Rat.data22_rat (rw : Rat w) (v : Tet) : PieceRat (data22 w v) :=
  ⟨rw.ends_rat _ _,rw.ends_rat _ _,⟨rw _ _,rw _ _⟩,⟨rw _ _,rw _ _⟩⟩

theorem Rat.data31_rat (rw : Rat w) (v : Tet) : Data31Rat (data31 w v) :=
  ⟨rw.sides_rat _,rw.singles_rat _ _,rw.singles_rat _ _⟩

theorem Rat.data40_rat (rw : Rat w) (v : Tet) : Data40Rat (data40 w v) := by
  refine ⟨rw.sides_rat _,?_,rw.singles_rat _ _,?_⟩
  · intro i
    fin_cases i <;> exact rw.ends_rat _ _
  · intro i k
    rw [data40_fans]
    exact rw.singles_rat _ _ k

#print axioms data22
#print axioms data31
#print axioms data40
#print axioms center_eq
#print axioms center40_eq
#print axioms data40_sides
#print axioms data40_fans
#print axioms Rat.ends_rat
#print axioms Rat.sides_rat
#print axioms Rat.singles_rat
#print axioms Rat.data22_rat
#print axioms Rat.data31_rat
#print axioms Rat.data40_rat
end
end PolyHex.TileRule
