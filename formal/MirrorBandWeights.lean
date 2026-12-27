import MirrorBandJoin
import WeightedTriangle

/-!
# The eighty side panels on the upper half

Each upper site has one positive weight. The two opposite-endpoint
weights alone determine the new point of a zero edge. This identifies
the two occurrences of every vertical split and fixes the eight rim
edges for the reflection construction.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed Reflection
open WeightedTriangle (cut cut_between cut_sum)
noncomputable section

abbrev Template := WeightedTriangle.Index
abbrev Top := Σ r, Carrier Template r

def weights (w : Site → ℝ) (k : Tile) : Fin 3 → ℝ := ![w (source k),w (first k),w (last k)]

def splitBase (w : Site → ℝ) (i : Fin 4) : Plane :=
  let a := w (false,odd i)
  let b := w (false,even i)
  (a/(a+b)) • base (odd i) + (b/(a+b)) • base (even i)

variable {w : Site → ℝ} (hw : ∀ p, 0 < w p)

include hw in
theorem weights_pos (k : Tile) (j : Fin 3) : 0 < weights w k j := by
  fin_cases j
  · exact hw (source k)
  · exact hw (first k)
  · exact hw (last k)

theorem weights_rat (rw : ∀ p, Rational.Scalar (w p)) (k : Tile) :
    Rational.Coords (weights w k) := by
  intro j
  fin_cases j
  · exact rw (source k)
  · exact rw (first k)
  · exact rw (last k)

include hw in
theorem base_marks : RimMarks (splitBase w) := by
  intro i
  have a := hw (false,odd i)
  have b := hw (false,even i)
  exact ⟨_,_,div_pos a (add_pos a b),div_pos b (add_pos a b),cut_sum a b,rfl⟩

theorem split_flat (w : Site → ℝ) (i : Fin 4) : flat (splitBase w i,0) =
    cut (mid (odd i)) (mid (even i)) (w (false,odd i)) (w (false,even i)) := by
  rw [cut,mid,mid,← map_smul,← map_smul,← map_add]
  exact congrArg flat (Prod.ext rfl (by simp))

namespace Model
variable (D : Model)

def splitHigh (w : Site → ℝ) (i : Fin 4) :=
  cut (D.hi i) (mid i) (w (true,i)) (w (false,i))

def nets (hw : ∀ p, 0 < w p) (k : Tile) : QuadNet (D.triangle k) Template :=
  WeightedTriangle.net (D.triple_independent k) (weights_pos hw k)

theorem nets_g (k : Tile) (j : Template) :
    (D.nets hw k).g j = (WeightedTriangle.net (D.triple_independent k) (weights_pos hw k)).g j :=
  rfl

theorem split_high (w : Site → ℝ) (i : Fin 4) :
    WeightedTriangle.split (D.triple (i,false)) (weights w (i,false)) = D.splitHigh w (odd i) := rfl

theorem split_base (w : Site → ℝ) (i : Fin 4) :
    WeightedTriangle.split (D.triple (i,true)) (weights w (i,true)) = flat (splitBase w i,0) :=
  (split_flat w i).symm

theorem compatible : D.Compatible (D.nets hw) (D.splitHigh w) (splitBase w) where
  left k := by
    have e := WeightedTriangle.side (D.triple_independent k) (weights_pos hw k) false
    obtain ⟨i,b⟩ := k
    cases b <;> exact e
  right k := by
    have e := WeightedTriangle.side (D.triple_independent k) (weights_pos hw k) true
    obtain ⟨i,b⟩ := k
    cases b <;> exact e
  high i := WeightedTriangle.half_edge (D.triple_independent (i,false))
    (weights_pos hw (i,false)) false
  low i := WeightedTriangle.half_edge (D.triple_independent (i,false))
    (weights_pos hw (i,false)) true
  start i := by
    rw [← D.split_base]
    exact WeightedTriangle.half_edge (D.triple_independent (i,true)) (weights_pos hw (i,true)) false
  finish i := by
    rw [← D.split_base]
    exact WeightedTriangle.half_edge (D.triple_independent (i,true)) (weights_pos hw (i,true)) true
  on_side i := openSegment_subset_segment ℝ _ _
    (cut_between _ _ (hw (true,i)) (hw (false,i)))
  marks := base_marks hw

def panels : Panels D.supports Top Tile := (D.compatible hw).panels

theorem cap_panel : (D.panels hw).g ⟨none,()⟩ = D.cap := rfl

theorem side_panel (k : Tile) (j : Template) :
    (D.panels hw).g ⟨some k,j⟩ = (D.nets hw k).g j := rfl

variable {D}

theorem Rational.point (hr : D.Rational) (p : Site) : RationalPoint (D.point p) := by
  unfold Model.point
  split
  · exact hr.hi _
  · exact mid_rat _

theorem Rational.triple (hr : D.Rational) (k : Tile) (j : Fin 3) :
    RationalPoint (D.triple k j) := by
  rw [D.triple_sites]
  fin_cases j
  · exact hr.point (source k)
  · exact hr.point (first k)
  · exact hr.point (last k)

theorem Rational.nets (hr : D.Rational) (rw : ∀ p, PolyHex.Rational.Scalar (w p)) (k : Tile) :
    (D.nets hw k).Rational :=
  WeightedTriangle.net_rat _ _ (hr.triple k) (weights_rat rw k)

theorem Rational.panels (hr : D.Rational) (rw : ∀ p, PolyHex.Rational.Scalar (w p)) :
    ∀ i j, RationalPoint (((D.panels hw).g i).v j) :=
  (D.compatible hw).upper_rat hr (hr.nets hw rw)

#print axioms splitHigh
#print axioms nets
#print axioms nets_g
#print axioms split_high
#print axioms split_base
#print axioms compatible
#print axioms panels
#print axioms cap_panel
#print axioms side_panel
#print axioms Rational.point
#print axioms Rational.triple
#print axioms Rational.nets
#print axioms Rational.panels
end Model
#print axioms weights_pos
#print axioms weights_rat
#print axioms base_marks
#print axioms split_flat
end
end PolyHex.MirrorBand
