import PanelSystem
import CubicalAssembly
import SideRational

/-!
# Rational mirror edges from rational upper panels

The two endpoints are extreme points of a segment which is extreme
in one upper panel. Thus both coordinates come from that panel.
-/
namespace PolyHex.Reflection.Panels
open Set Cubical Prescribed

variable {ι κ τ : Type} {P : Supports ι} (D : Panels P κ τ)

theorem edge_corners (j : τ) :
    ∃ (i : κ) (a b : Fin 4), (D.g i).v a = flat ((D.edge j).1,0) ∧
      (D.g i).v b = flat ((D.edge j).2,0) := by
  obtain ⟨i,h⟩ := D.along j
  have tr := flat_extreme h
  change IsExtreme ℝ (flat '' (flat.symm '' (D.g i).body))
    (flat '' liftRim (segment ℝ (D.edge j).1 (D.edge j).2)) at tr
  rw [flat_radial_patch,flat_liftRim_segment] at tr
  have sub : (D.g i).body.extremePoints ℝ ⊆ range (D.g i).v := extremePoints_convexHull_subset
  obtain ⟨a,ha⟩ := sub (tr.extremePoints_subset_extremePoints (segment_endpoint _ _))
  rw [segment_symm] at tr
  obtain ⟨b,hb⟩ := sub (tr.extremePoints_subset_extremePoints (segment_endpoint _ _))
  exact ⟨i,a,b,ha,hb⟩

theorem edge_rational (rat : ∀ i u, RationalPoint ((D.g i).v u)) (j : τ) :
    RationalPoint (flat ((D.edge j).1,0)) ∧ RationalPoint (flat ((D.edge j).2,0)) := by
  obtain ⟨i,a,b,ha,hb⟩ := D.edge_corners j
  rw [← ha,← hb]
  exact ⟨rat i a,rat i b⟩

theorem edge_coords (rat : ∀ i u, RationalPoint ((D.g i).v u)) (j : τ) :
    Rational.Coords (D.edge j).1 ∧ Rational.Coords (D.edge j).2 := by
  obtain ⟨ha,hb⟩ := D.edge_rational rat j
  exact ⟨((flat_rational_iff _).mp ha).1,((flat_rational_iff _).mp hb).1⟩

#print axioms edge_corners
#print axioms edge_rational
#print axioms edge_coords
end PolyHex.Reflection.Panels
