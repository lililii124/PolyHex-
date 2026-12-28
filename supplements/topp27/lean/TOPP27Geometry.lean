import TOPP27
import CheckScope

namespace PolyHex.Prescribed.Unnumbered
open Set Cubical BoundaryQuads
variable {K : Set X} {B : Finset Tuple}

theorem topp27_explicit_geometry (d : Domain K) (s : Surface K B)
    (sc : SimplyConnectedSpace (↥K)) :
    (∃ C : Finset (Set X),
      (K = ⋃ A ∈ C, A) ∧
      (∀ A ∈ C, IsCompact A ∧ Convex ℝ A ∧ (interior A).Nonempty ∧
        Nonempty (FacePoset A ≃o FacePoset CubeExample.cube)) ∧
      (∀ A ∈ C, ∀ D ∈ C, A ≠ D → Disjoint (interior A) D) ∧
      (∀ A ∈ C, ∀ D ∈ C, Assembly.Face A (A ∩ D) ∧ Assembly.Face D (A ∩ D)) ∧
      (∀ A ∈ C, ∀ S, Facet A S → ∃ v : Tuple, StrictPlanar v ∧ S = body v) ∧
      (∀ S, ((∃ A ∈ C, Facet A S) ∧ S ⊆ frontier K) ↔ ∃ v ∈ B, S = body v) ∧
      (∀ x y, ((x ≠ y ∧ ∃ A ∈ C, IsExtreme ℝ A (segment ℝ x y)) ∧
        segment ℝ x y ⊆ frontier K) ↔ Edge B {x,y}) ∧
      (∀ x, (x ∈ frontier K ∧ ∃ A ∈ C, x ∈ A.extremePoints ℝ) ↔ ∃ v ∈ B, x ∈ range v) ∧
      (∀ x y z, Edge B {x,y} → z ∈ openSegment ℝ x y →
        ∀ A ∈ C, z ∉ A.extremePoints ℝ) ∧
      (RationalSurface B → RationalMesh C) ∧
      (∀ δ T, Triangulation K B δ T → C.card ≤ 385568 * T.card)) ↔
    B.card % 2 = 0 :=
  (explicit_geometry d s).trans (cycles_iff_even_of_simply_connected d s sc)

#print axioms topp27_explicit_geometry
end PolyHex.Prescribed.Unnumbered
