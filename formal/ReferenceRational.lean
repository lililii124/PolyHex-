import ReferenceAligned
import Rational
import TetAssembly

/-!
# Rational coordinates of the four certified reference tilings

The retained tetrahedra use integer triples and a common scale. The
same tables describe the convex hulls of the two passage solids.
Both rationality statements follow directly from those coordinates.
-/
namespace PolyHex
open Set Cubical Prescribed

namespace TetCover
variable {n : ℕ} {R s U : Set X}

def Rational (C : TetCover n R) : Prop := ∀ i j, RationalPoint (C.v i j)

theorem Rational.map {C : TetCover n R} (h : C.Rational)
    (e : Projection.H ≃ₗ[ℝ] Projection.H) (hr : PolyHex.Rational.RationalMap e.toLinearMap)
    (pos : Projection.PositiveOn e.toLinearMap s) (sub : R ⊆ s) :
    (C.map e pos sub).Rational :=
  fun i j => (PolyHex.Rational.projective hr (h i j)).2

theorem Rational.mapRest {C : TetCover n (closure (interior s \ U))} (h : C.Rational)
    (e : Projection.H ≃ₗ[ℝ] Projection.H) (hr : PolyHex.Rational.RationalMap e.toLinearMap)
    (pos : Projection.PositiveOn e.toLinearMap s) (compact : IsCompact s) (sub : U ⊆ s) :
    (C.mapRest e pos compact sub).Rational :=
  fun i j => (PolyHex.Rational.projective hr (h i j)).2

#print axioms Rational
#print axioms Rational.map
#print axioms Rational.mapRest
end TetCover

theorem Turns.Point.rational (p : Turns.Point) (k : ℤ) : RationalPoint (p.real k) := by
  have rat (a : ℤ) : PolyHex.Rational.Scalar (a : ℝ) := ⟨a,by norm_num⟩
  intro j
  fin_cases j
  · exact (rat p.x).div (rat k)
  · exact (rat p.y).div (rat k)
  · exact (rat p.z).div (rat k)

namespace TileCert
open Turns (Point)

theorem hull_rational {pts : List Point} {k : ℤ} {x : X}
    (h : x ∈ (hull pts k).extremePoints ℝ) : RationalPoint x := by
  obtain ⟨p,_,rfl⟩ := extremePoints_convexHull_subset h
  exact p.rational k

theorem retain_rational {ts cs : List Block} {k : ℤ} {P U : Set X}
    (m : Mesh (ts ++ cs) k) (h : Pairs (ts ++ cs))
    (cover : support (ts ++ cs) k = P) (tmp : support cs k = U) :
    (retain m h cover tmp).Rational := by
  intro i j
  change RationalPoint ((slot ts i).val.real k j)
  rw [Block.at_get]
  exact Turns.Point.rational _ _

#print axioms hull_rational
#print axioms retain_rational
end TileCert

open TileCert

theorem TetPassage.block_rational (m : Bool) (u : Corner) :
    RationalPoint ((TetPassage.block m).cell.corner u) := by
  have h := (TetPassage.block m).cell.extreme u
  rw [TetPassage.block_body] at h
  cases m
  · rw [← T0.band_eq] at h
    exact hull_rational h
  · rw [← T1.band_eq] at h
    exact hull_rational h

theorem rational_tetra_reference (m : Bool) :
    ∃ C : TetCover (if m then 26 else 25)
        (closure (interior (Tet TetPassage.v) \ TetPassage.solid m)),
      C.Rational ∧ ∃ S : Set (Set X), C.HasSkin S ∧
      range (Aperture.ring (TetPassage.entry m)) ⊆ S ∧
      range (Aperture.ring (TetPassage.exit m)) ⊆ S ∧ C.Preserve (Tet TetPassage.v) ∧
      C.Along (TetPassage.solid m) := by
  cases m
  · exact ⟨T0.filling,retain_rational T0.full_mesh T0.pairs T0.full_eq T0.temp_eq,
      _,T0.skin_exact,range_subset_iff.mpr T0.entry_ring,range_subset_iff.mpr T0.exit_ring,
      T0.preserve,T0.aligned⟩
  · exact ⟨T1.filling,retain_rational T1.full_mesh T1.pairs T1.full_eq T1.temp_eq,
      _,T1.skin_exact,range_subset_iff.mpr T1.entry_ring,range_subset_iff.mpr T1.exit_ring,
      T1.preserve,T1.aligned⟩

theorem rational_turn_reference (b : Bool) :
    ∃ C : TetCover (if b then 81 else 102)
        (closure (interior Turns.roof \ ⋃ i, Turns.band b i)),
      C.Rational ∧ ∃ S : Set (Set X), C.HasSkin S ∧ range (Aperture.ring Turns.exitTri) ⊆ S ∧
      C.Preserve Turns.roof ∧ ∀ j, C.Along (Turns.band b j) := by
  cases b
  · exact ⟨P0.filling,retain_rational P0.full_mesh P0.pairs P0.full_eq P0.temp_eq,
      _,P0.skin_exact,range_subset_iff.mpr P0.exit_ring,P0.preserve,P0.aligned⟩
  · exact ⟨P1.filling,retain_rational P1.full_mesh P1.pairs P1.full_eq P1.temp_eq,
      _,P1.skin_exact,range_subset_iff.mpr P1.exit_ring,P1.preserve,P1.aligned⟩

#print axioms Turns.Point.rational
#print axioms TetPassage.block_rational
#print axioms rational_tetra_reference
#print axioms rational_turn_reference
end PolyHex
