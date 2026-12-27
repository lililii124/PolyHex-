import MirrorBandIntegers
import TurnPlanes
import TetPlanes
import TurnBands

/-!
# Charts for the two passages and the eight turn bands

The integer rows clear the same coordinate scales as the support
certificates. All ten charts use the same geometric transfer argument.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Turns (turn layer caps)
open TetPassage (entry exit)
open IntData (Steps Check)
noncomputable section

def rowSteps (r : Turns.Row) : Steps := ![r.m0,r.m1,r.m2,r.m3]

def turnSteps (b : Bool) : Fin 4 → Steps :=
  ![fun _ => 1,rowSteps (turn b).first,rowSteps (turn b).second,rowSteps (turn b).third]

def turnFactor (j : Fin 4) : ℤ := if j = 0 then 12 else 1

theorem turn_check (b : Bool) (j : Fin 4) :
    Check (caps b j.castSucc) (caps b j.succ) (turnFactor j) (turnSteps b j) := by
  cases b <;> fin_cases j <;> decide

theorem cast_factor (j : Fin 4) : (turnFactor j : ℝ) = if j = 0 then 12 else 1 := by
  unfold turnFactor
  split <;> norm_num

def turnData (b : Bool) (j : Fin 4) :
    ColumnData (layer b j.castSucc) (layer b j.succ) (if j = 0 then 12 else 1) := by
  rw [← cast_factor]
  exact IntData.data (turn_check b j) (turn b).den (Classical.choice (Turns.planes b j))

theorem turn_hull (b : Bool) (j : Fin 4) :
    hull (layer b j.castSucc) (layer b j.succ) = Turns.band b j := hull_eq _ _

def tetraStart (m : Bool) : Turns.Quad :=
  if m then ⟨⟨10,16,0⟩,⟨9,12,0⟩,⟨14,8,0⟩,⟨15,12,0⟩⟩
  else ⟨⟨10,10,0⟩,⟨15,9,0⟩,⟨14,14,0⟩,⟨9,15,0⟩⟩

def tetraEnd (m : Bool) : Turns.Quad :=
  if m then ⟨⟨10,0,16⟩,⟨9,0,12⟩,⟨14,0,8⟩,⟨15,0,12⟩⟩
  else ⟨⟨10,0,10⟩,⟨15,0,9⟩,⟨14,0,14⟩,⟨9,0,15⟩⟩

def tetraSteps (m : Bool) : Steps := if m then ![16,12,8,12] else ![10,9,14,15]

theorem tetra_check (m : Bool) : Check (tetraStart m) (tetraEnd m) 1 (tetraSteps m) := by
  cases m <;> decide

theorem start_eq (m : Bool) : Aperture.corner (entry m) = (tetraStart m).real 36 := by
  funext j i
  cases m <;> fin_cases j <;> fin_cases i <;>
    norm_num [Aperture.corner,StellarMap.evaluate_apply,Fin.sum_univ_three,
      Aperture.coeff,entry,TetPassage.v,Frame.referenceTetra,tetraStart,
      Turns.Quad.real,Turns.Quad.vertex,Turns.Point.real] <;> rfl

theorem end_eq (m : Bool) : Aperture.corner (exit m) = (tetraEnd m).real 36 := by
  funext j i
  cases m <;> fin_cases j <;> fin_cases i <;>
    norm_num [Aperture.corner,StellarMap.evaluate_apply,Fin.sum_univ_three,
      Aperture.coeff,exit,TetPassage.v,Frame.referenceTetra,tetraEnd,
      Turns.Quad.real,Turns.Quad.vertex,Turns.Point.real] <;> rfl

def tetData (b : Bool) :
    ColumnData (Aperture.corner (entry b)) (Aperture.corner (exit b)) 1 := by
  have p := Classical.choice (TetPassage.planes b)
  rw [start_eq,end_eq] at p ⊢
  have h := IntData.data (tetra_check b) 36 p
  rw [Int.cast_one] at h
  exact h

theorem tet_hull (b : Bool) :
    hull (Aperture.corner (entry b)) (Aperture.corner (exit b)) = TetPassage.solid b := by
  rw [TetPassage.solid,Aperture.cap,Aperture.cap,convexHull_convexHull_union_left,
    convexHull_convexHull_union_right,hull]

#print axioms turn_check
#print axioms cast_factor
#print axioms turnData
#print axioms turn_hull
#print axioms tetra_check
#print axioms start_eq
#print axioms end_eq
#print axioms tetData
#print axioms tet_hull
end
end PolyHex.MirrorBand
