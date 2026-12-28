import TOPP27Geometry

/-!
External signature checks. All proof terms here are applications to the
stated assumptions only. There is no implicit chart, mesh, colouring,
triangulation or manifold type class.
-/
open PolyHex PolyHex.Cubical PolyHex.Prescribed PolyHex.Prescribed.Unnumbered
open Set

example : ∀ {K : Set X} {B : Finset Tuple},
    Domain K → Surface K B → SimplyConnectedSpace (↥K) →
    ∀ E : Finset (Set X), (∀ e ∈ E, Edge B e) →
    Unordered.EvenDegrees E → Unordered.Bounds K E → E.card % 2 = 0 :=
  @boundary_parity_of_simply_connected

example : ∀ {K : Set X} {B : Finset Tuple},
    Domain K → Surface K B → SimplyConnectedSpace (↥K) →
    ∀ E : Finset (Set X), (∀ e ∈ E, Edge B e) → Unordered.EvenDegrees E →
    E.card % 2 = 0 := @all_boundary_cycles_even

example : ∀ {K : Set X} {B : Finset Tuple},
    Domain K → Surface K B → SimplyConnectedSpace (↥K) →
    (Cycles K B ↔ B.card % 2 = 0) := @cycles_iff_even_of_simply_connected

example : ∀ {K : Set X} {B : Finset Tuple},
    Domain K → Surface K B → SimplyConnectedSpace (↥K) →
    ((∃ C : Finset (Set X), Unnumbered.Mesh K B C) ↔ B.card % 2 = 0) :=
  @topp27

example : ∀ {K : Set X} {B : Finset Tuple},
    Domain K → Surface K B → SimplyConnectedSpace (↥K) → B.card % 2 = 0 →
    ∃ C : Finset (Set X), Unnumbered.Mesh K B C := @topp27_sufficiency

example : ∀ {K : Set X} {B : Finset Tuple},
    Domain K → Surface K B → SimplyConnectedSpace (↥K) →
    ((∃ C, Unnumbered.Mesh K B C ∧ (RationalSurface B → RationalMesh C) ∧
      ∀ δ T, Triangulation K B δ T → C.card ≤ 385568 * T.card) ↔ B.card % 2 = 0) :=
  @topp27_simultaneous

#print axioms boundary_parity_of_simply_connected
#print axioms cycles_iff_even_of_simply_connected
#print axioms topp27
#print axioms topp27_sufficiency
#print axioms all_boundary_cycles_even
#print axioms topp27_simultaneous
#print axioms topp27_explicit_geometry

#print topp27
#print topp27_sufficiency
#print topp27_explicit_geometry
#print Domain
#print Manifold
#print Surface
#print StrictPlanar
#print SimplyConnectedSpace
#print Cycles
#print Unnumbered.Mesh
