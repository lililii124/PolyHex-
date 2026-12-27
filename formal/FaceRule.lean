import CarriedEdges

/-!
# Data shared by all tetrahedra, indexed in physical space

An unordered pair selects a table. Evaluating it at the endpoints
gives the two edge weights, and evaluating it at a third vertex gives
the singleton weight for the triangle. A monochromatic face is coned
from its centroid, with this same convention on the fan triangles.
-/
namespace PolyHex.TileRule
open Cubical Set Prescribed
open RealWeights (Positive)
noncomputable section
abbrev Weight := Set X → X → Positive

def Rat (w : Weight) : Prop := ∀ E x, Rational.Scalar (w E x).val

def center (s x y : X) : X := (1/3:ℝ) • (s+x+y)

theorem center_swap (s x y) : center s x y = center s y x := by
  rw [center,center,add_right_comm]

theorem center_rotate (s x y) : center s x y = center x y s := by
  rw [center,center,add_assoc,add_comm s]

variable {K : Set X} {I : Type}

def Mixed (w : Weight) (L : HexFilling K I) (s x y : X) : Prop :=
  WeightedTriangle.Carried L ![s,x,y] ![(w {x,y} s).val,(w {x,y} x).val,(w {x,y} y).val]

def Fits (w : Weight) (L : HexFilling K I) (v : LocalSplit.Tet) (c : Fin 4 → Bool) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → c j = c k →
    (c i ≠ c j → Mixed w L (v i) (v j) (v k)) ∧
    (c i = c j → Mixed w L (center (v i) (v j) (v k)) (v j) (v k))

def splitPoint (w : Weight) (x y : X) :=
  WeightedTriangle.cut x y (w {x,y} x).val (w {x,y} y).val

theorem split_between (w : Weight) (x y : X) :
    splitPoint w x y ∈ openSegment ℝ x y :=
  WeightedTriangle.cut_between x y (w {x,y} x).property (w {x,y} y).property

theorem split_swap (w : Weight) (x y : X) : splitPoint w x y = splitPoint w y x := by
  rw [splitPoint,splitPoint,pair_comm x y,WeightedTriangle.cut_symm]

variable {w : Weight} {L : HexFilling K I} {s x y : X}

theorem Mixed.swap (h : Mixed w L s x y) : Mixed w L s y x := by
  unfold Mixed at *
  rw [pair_comm y x]
  exact h.swap

theorem Mixed.whole (h : Mixed w L s x y) : L.HasFace (segment ℝ s x) :=
  WeightedTriangle.Carried.full h

theorem Mixed.left (h : Mixed w L s x y) : L.HasFace (segment ℝ x (splitPoint w x y)) :=
  WeightedTriangle.Carried.start h

theorem Mixed.right (h : Mixed w L s x y) : L.HasFace (segment ℝ (splitPoint w x y) y) :=
  WeightedTriangle.Carried.stop h

theorem Mixed.common {B : Set X} {J : Type} {N : HexFilling B J}
    (h : Mixed w L s x y) (g : Mixed w N s x y) : LocalSplit.Common L N (Tri ![s,x,y]) :=
  LocalSplit.Common.carried h g

#print axioms Rat
#print axioms center_swap
#print axioms center_rotate
#print axioms Mixed
#print axioms Fits
#print axioms split_between
#print axioms split_swap
#print axioms Mixed.swap
#print axioms Mixed.whole
#print axioms Mixed.left
#print axioms Mixed.right
#print axioms Mixed.common
end
end PolyHex.TileRule
