import FacetSlots
import KernelStart
import TriBudget

/-!
# Closing the incidence step of Theorem 1

An input quadrilateral only needs one geometric occurrence as an exposed
face of an individual cell. The topology of the frontier, the full cell
interiors and the geometric mesh axioms determine all multiplicities.
-/
namespace PolyHex.Prescribed
open Set Cubical FacetGeometry
variable {K : Set X} {F q T H : ℕ} {Q : Grid K F q}

/-- A purely geometric realization. No counts, side pairs, or private points
    are fields. The six facets in each cell carry independent local labels. -/
structure Geometric (Q : Grid K F q) (H : ℕ) where
  mesh : Mesh K (Fin H)
  regular : Regular mesh
  side : Pairing.Place H → Quad
  labels : FacetGeometry.Labels mesh side
  caps : Caps mesh Q

namespace Geometric
variable (G : Geometric Q H)

def Rational : Prop := ∀ i u, RationalPoint ((G.mesh.cell i).corner u)

theorem all_pairs : Pairing.Mates Q G.side :=
  geometric_pairs G.regular G.labels G.caps

def withTable (t : Pairing.Table Q G.side) : Output Q where
  H := H
  I := t.I
  mesh := G.mesh
  full := G.regular.full
  separate := G.regular.distinct
  inc := t.inc
  face := t.face
  ids := t.ids
  slots := by
    intro i a b e
    exact G.labels.distinct i ((t.names i a).symm.trans
      ((congrArg (fun j => (t.face j).body) e).trans (t.names i b)))
  listed := by
    intro i S
    rw [G.labels.listed]
    exact exists_congr fun k => by rw [t.names]
  boundary := t.boundary

theorem complete : ∃ M : Output Q, M.H = H ∧ (M.Rational ↔ G.Rational) ∧
    List.ofFn M.mesh.cell = List.ofFn G.mesh.cell := by
  obtain ⟨t⟩ := Pairing.enumerate G.all_pairs
  exact ⟨G.withTable t,rfl,Iff.rfl,rfl⟩

include G in
theorem necessary (d : Domain K) : Conditions Q := by
  obtain ⟨M,_⟩ := G.complete
  exact only_if d Q ⟨M⟩

end Geometric

def Output.geometric (M : Output Q) : Geometric Q M.H where
  mesh := M.mesh
  regular := ⟨M.full,M.separate⟩
  side := fun p => M.face (M.inc.slot p.1 p.2)
  labels := ⟨fun i _ _ e => M.slots i (M.ids e), M.listed⟩
  caps := fun f => by
    obtain ⟨i,h⟩ := M.boundary_face f
    exact ⟨i,h.1.2.2.2⟩

theorem geometric_iff (Q : Grid K F q) (H : ℕ) :
    Nonempty (Geometric Q H) ↔ ∃ M : Output Q, M.H = H := by
  constructor
  · rintro ⟨G⟩
    obtain ⟨M,h,_⟩ := G.complete
    exact ⟨M,h⟩
  · rintro ⟨M,rfl⟩
    exact ⟨M.geometric⟩

namespace Pieces
variable (p : Pieces K)

theorem automatic_pairs (cap : Caps p.combined Q) : Pairing.Mates Q p.side :=
  geometric_pairs (m:=p.combined) ⟨fun _ => p.full _ _,p.separate⟩
    ⟨p.distinct,p.local_facets⟩ cap

theorem bound (k : ℕ) (budget : ∀ i, p.count i ≤ k) : p.H ≤ p.n*k := by
  have h := Assembly.uniform_bound (J:=fun i => Fin (p.count i)) k
    (fun i => by simpa only [Fintype.card_fin] using budget i)
  rw [← Fintype.card_congr p.index,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem from_caps (cap : Caps p.combined Q) (d : Domain K) :
    ∃ M : Output Q, M.H = p.H ∧ ExactBoundary Q M ∧ (p.Rational → M.Rational) := by
  obtain ⟨M,e,r,_⟩ := p.realize (p.automatic_pairs cap)
  exact ⟨M,e,M.exact d.compact,r⟩

end Pieces

/-- A construction interface with no slot-pairing obligation and no run
    ledger. The constants bound regions per tetrahedron, additional regions
    per face, and the local number of hexahedra in each region. -/
def LocalConstruction (a b k : ℕ) : Prop :=
  ∀ {K : Set X} {F q T : ℕ}, Domain K → ∀ Q : Grid K F q, F % 2 = 0 →
    Marking Q → Q.Selection → ∀ {diag} (tri : Compatible Q diag T),
      ∃ p : Pieces K, Caps p.combined Q ∧ (Q.Rational → tri.Rational → p.Rational) ∧
        p.n ≤ a*T + b*F ∧ ∀ i, p.count i ≤ k

variable {a b k : ℕ}

theorem from_local (build : LocalConstruction a b k) (d : Domain K)
    (Q : Grid K F q) (h : Conditions Q) {diag} (tri : Compatible Q diag T) :
    ∃ M : Output Q, ExactBoundary Q M ∧
      (Q.Rational → tri.Rational → M.Rational) ∧ M.H ≤ ((a+2*b)*k)*T := by
  obtain ⟨even,⟨e⟩⟩ := (conditions_iff_marks d Q).mp h
  obtain ⟨sel⟩ := Q.selection_exists
  obtain ⟨p,caps,rat,num,localSize⟩ := build d Q even e sel tri
  obtain ⟨M,size,bd,r⟩ := p.from_caps caps d
  refine ⟨M,bd,fun u v => r (rat u v),?_⟩
  have limit := num.trans (Nat.add_le_add_left (Nat.mul_le_mul_left b tri.face_bound) (a*T))
  rw [size]
  refine (p.bound k localSize).trans ((Nat.mul_le_mul_right k limit).trans ?_)
  exact le_of_eq (by ring)

theorem reduce_local (start : StartOutsideKernel) (build : LocalConstruction a b k) :
    TheoremOne := by
  refine remaining.mpr ⟨?_,?_,(a+2*b)*k,?_⟩
  · intro K F q d Q h
    obtain ⟨diag,T,tri,_⟩ := start_of_remainder start d Q
    obtain ⟨M,_⟩ := from_local build d Q h tri
    exact ⟨M⟩
  · intro K F q d Q h rat
    obtain ⟨diag,T,tri,r⟩ := start_of_remainder start d Q
    obtain ⟨M,_,u,_⟩ := from_local build d Q h tri
    exact ⟨M,u rat (r rat)⟩
  · intro K F q T d Q h diag ht
    obtain ⟨tri⟩ := ht
    obtain ⟨M,_,_,bound⟩ := from_local build d Q h tri
    exact ⟨M,bound⟩

#print axioms Geometric.all_pairs
#print axioms Geometric.withTable
#print axioms Geometric.complete
#print axioms Geometric.necessary
#print axioms Output.geometric
#print axioms geometric_iff
#print axioms Pieces.automatic_pairs
#print axioms Pieces.bound
#print axioms Pieces.from_caps
#print axioms from_local
#print axioms reduce_local

end PolyHex.Prescribed
