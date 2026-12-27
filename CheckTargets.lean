import BoundaryJoint
import CubePrescribed

/-!
These checks live outside the proof modules. Their imports come from
the clean build. The first test must elaborate without any arguments.
The following tests spell out the conditions and the comparison bound.
-/
example : PolyHex.Prescribed.TheoremOne :=
  PolyHex.Prescribed.prescribed_boundary

namespace PolyHex.Prescribed
open Set Cubical

example : (∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q,
    Nonempty (Output Q) ↔ Conditions Q) ∧ RationalClaim ∧ LinearClaim :=
  prescribed_boundary

example : HomologyTheorem := homology_boundary
example : CycleLatticeTheorem := cycle_lattice_boundary
example : Unnumbered.Statement := Unnumbered.prescribed

example {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
    (d : Domain K) (h : Conditions Q) (t : Compatible Q diag T) :
    ∃ M : Output Q, M.H ≤ 385568 * T ∧ (Q.Rational → M.Rational) :=
  construct_joint d h t

namespace Unnumbered
example {K : Set X} {B : Finset Tuple} (d : Polyhedral K) (s : Surface K B) :
    (∃ C, Mesh K B C ∧ (RationalSurface B → RationalMesh C) ∧
      ∀ diag T, Triangulation K B diag T → C.card ≤ 385568 * T.card) ↔
      B.card % 2 = 0 ∧ ∀ E : Finset (Set X), (∀ e ∈ E, Edge B e) →
        Unordered.EvenDegrees E → Unordered.Bounds K E → E.card % 2 = 0 :=
  simultaneous d s
end Unnumbered

#print TheoremOne
#print RationalClaim
#print LinearClaim
#check prescribed_boundary
#check construct
#check construct_joint
#check Compatible.rational_same_size
#check homology_boundary
#check cycle_lattice_boundary
#check Unnumbered.statement_iff
#check Unnumbered.simultaneous
#check Unnumbered.Mesh.planar_facets
#check Unnumbered.Mesh.exact_vertices
#check Unnumbered.Mesh.exact_edges
#check Unnumbered.Mesh.intact
#check Unnumbered.Lists.cycle_class
#check PolyHex.CubeExample.prescribed_instance
#check PolyHex.CubeExample.prescribed_counted
#print axioms prescribed_boundary
#print axioms construct
#print axioms construct_joint
#print axioms Compatible.rational_same_size
#print axioms homology_boundary
#print axioms cycle_lattice_boundary
#print axioms Unnumbered.statement_iff
#print axioms Unnumbered.simultaneous
#print axioms Unnumbered.Mesh.planar_facets
#print axioms Unnumbered.Mesh.exact_vertices
#print axioms Unnumbered.Mesh.exact_edges
#print axioms Unnumbered.Mesh.intact
#print axioms Unnumbered.Lists.cycle_class
#print axioms PolyHex.CubeExample.prescribed_instance
#print axioms PolyHex.CubeExample.prescribed_counted
end PolyHex.Prescribed
