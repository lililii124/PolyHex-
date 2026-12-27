import CubePosetConverse
import HexCertificate
import AutomaticAssembly

/-!
# An output described solely by its family of convex bodies

Each cell is specified by its set of points and the order type of its
geometric faces. The corner maps, quadrilateral labels and pairing
table can all be recovered without changing any of the bodies.
-/
namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q H : ℕ} {Q : Grid K F q}

structure LatticeMesh (Q : Grid K F q) (H : ℕ) where
  body : Fin H → Set X
  compact : ∀ i, IsCompact (body i)
  convex : ∀ i, Convex ℝ (body i)
  cube : ∀ i, Nonempty (FacePoset (body i) ≃o FacePoset CubeExample.cube)
  distinct : Function.Injective body
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ body i
  meet : ∀ i j, IsExtreme ℝ (body i) (body i ∩ body j) ∧
    IsExtreme ℝ (body j) (body i ∩ body j)
  skin : ∀ S, ((∃ i, Facet (body i) S) ∧ S ⊆ frontier K) ↔
    ∃ f, S = (Q.quad f).body

def LatticeMesh.Rational (L : LatticeMesh Q H) : Prop :=
  ∀ i, ∀ x ∈ (L.body i).extremePoints ℝ, RationalPoint x

def Output.lattice (M : Output Q) : LatticeMesh Q M.H where
  body i := (M.mesh.cell i).body
  compact i := ((hexCell_iff_unitCube _).mp ⟨M.mesh.cell i,rfl⟩).1
  convex i := (M.mesh.cell i).convex
  cube i := ⟨M.unitCubeIso i⟩
  distinct := M.separate
  cover := M.mesh.cover
  meet i j := ⟨M.mesh.meet i j,by rw [inter_comm]; exact M.mesh.meet j i⟩
  skin := M.exact_facets

namespace LatticeMesh
variable (L : LatticeMesh Q H)

theorem rational_iff (m : Mesh K (Fin H)) (same : ∀ i, (m.cell i).body = L.body i) :
    L.Rational ↔ ∀ i u, RationalPoint ((m.cell i).corner u) := by
  constructor
  · intro rat i u
    apply rat i
    rw [← same]
    exact (m.cell i).extreme u
  · intro rat i x hx
    rw [← same,(m.cell i).vertices] at hx
    obtain ⟨u,rfl⟩ := hx
    exact rat i u

theorem geometric : ∃ G : Geometric Q H, ∀ i, (G.mesh.cell i).body = L.body i := by
  choose c same using fun i => (hexCell_iff_unitCube (L.body i)).mpr
    ⟨L.compact i,L.convex i,L.cube i⟩
  let m : Mesh K (Fin H) := {
    cell := c
    cover := fun x => by simp only [same]; exact L.cover x
    meet := fun i j => by rw [same,same]; exact (L.meet i j).1 }
  have regular : FacetGeometry.Regular m := by
    refine ⟨fun i => (c i).interior_nonempty,?_⟩
    intro i j he
    exact L.distinct ((same i).symm.trans (he.trans (same j)))
  let P := fun i => Classical.choice (c i).exists_planes
  let s := fun a : Pairing.Place H => (P a.1).quad a.2
  have labels : FacetGeometry.Labels m s :=
    ⟨fun i => (P i).certified.distinct,fun i S => (c i).facet_iff S⟩
  have caps : FacetGeometry.Caps m Q := by
    intro f
    obtain ⟨⟨i,h⟩,_⟩ := (L.skin (Q.quad f).body).mpr ⟨f,rfl⟩
    rw [← same] at h
    exact ⟨i,h.1.2.2.2⟩
  exact ⟨⟨m,regular,s,labels,caps⟩,same⟩

/-- The indexed cell bodies, the cell count and rationality all survive
the choice of local labels and the reconstruction of global incidences. -/
theorem complete : ∃ M : Output Q, ∃ h : M.H = H, (M.Rational ↔ L.Rational) ∧
    ∀ i : Fin H, (M.mesh.cell (Fin.cast h.symm i)).body = L.body i := by
  obtain ⟨G,same⟩ := L.geometric
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  exact ⟨G.withTable t,rfl,(L.rational_iff G.mesh same).symm,same⟩

#print axioms rational_iff
#print axioms geometric
#print axioms complete
end LatticeMesh

theorem Output.lattice_rational (M : Output Q) : M.lattice.Rational ↔ M.Rational :=
  M.lattice.rational_iff M.mesh (fun _ => rfl)

theorem lattice_iff (Q : Grid K F q) (H : ℕ) :
    Nonempty (LatticeMesh Q H) ↔ ∃ M : Output Q, M.H = H := by
  constructor
  · rintro ⟨L⟩
    obtain ⟨M,h,_⟩ := L.complete
    exact ⟨M,h⟩
  · rintro ⟨M,rfl⟩
    exact ⟨M.lattice⟩

theorem lattice_rational_iff (Q : Grid K F q) (H : ℕ) :
    (∃ L : LatticeMesh Q H, L.Rational) ↔ ∃ M : Output Q, M.H = H ∧ M.Rational := by
  constructor
  · rintro ⟨L,rat⟩
    obtain ⟨M,h,r,_⟩ := L.complete
    exact ⟨M,h,r.mpr rat⟩
  · rintro ⟨M,rfl,rat⟩
    exact ⟨M.lattice,M.lattice_rational.mpr rat⟩

theorem lattice_exists_iff (Q : Grid K F q) :
    (∃ H, Nonempty (LatticeMesh Q H)) ↔ HasMesh Q := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨M,_⟩ := (lattice_iff Q H).mp h
    exact ⟨M⟩
  · rintro ⟨M⟩
    exact ⟨M.H,⟨M.lattice⟩⟩

theorem lattice_exists_rational_iff (Q : Grid K F q) :
    (∃ H, ∃ L : LatticeMesh Q H, L.Rational) ↔ ∃ M : Output Q, M.Rational := by
  constructor
  · rintro ⟨H,h⟩
    obtain ⟨M,_,rat⟩ := (lattice_rational_iff Q H).mp h
    exact ⟨M,rat⟩
  · rintro ⟨M,rat⟩
    exact ⟨M.H,M.lattice,M.lattice_rational.mpr rat⟩

theorem lattice_bounded_iff (Q : Grid K F q) (n : ℕ) :
    (∃ H ≤ n, Nonempty (LatticeMesh Q H)) ↔ ∃ M : Output Q, M.H ≤ n := by
  constructor
  · rintro ⟨H,lim,h⟩
    obtain ⟨M,rfl⟩ := (lattice_iff Q H).mp h
    exact ⟨M,lim⟩
  · rintro ⟨M,lim⟩
    exact ⟨M.H,lim,⟨M.lattice⟩⟩

/-- The three assertions with every output described by convex bodies,
their face posets and geometric intersections. -/
def LatticeTheorem : Prop :=
  (∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q,
    (∃ H, Nonempty (LatticeMesh Q H)) ↔ Conditions Q) ∧
  (∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q, Conditions Q →
    Q.Rational → ∃ H, ∃ L : LatticeMesh Q H, L.Rational) ∧
  (∃ c : ℕ, ∀ {K : Set X} {F q T : ℕ}, Domain K → ∀ Q : Grid K F q,
    Conditions Q → ∀ diag, Nonempty (Compatible Q diag T) →
      ∃ H ≤ c * T, Nonempty (LatticeMesh Q H))

theorem lattice_theorem_iff : LatticeTheorem ↔ TheoremOne := by
  simp only [LatticeTheorem,TheoremOne,RationalClaim,LinearClaim,lattice_exists_iff,
    lattice_exists_rational_iff,lattice_bounded_iff]

#print axioms LatticeMesh
#print axioms LatticeMesh.Rational
#print axioms Output.lattice
#print axioms Output.lattice_rational
#print axioms lattice_iff
#print axioms lattice_rational_iff
#print axioms lattice_exists_iff
#print axioms lattice_exists_rational_iff
#print axioms lattice_bounded_iff
#print axioms LatticeTheorem
#print axioms lattice_theorem_iff
end PolyHex.Prescribed
