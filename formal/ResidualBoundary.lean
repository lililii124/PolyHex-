import PlacedCaps
import PlacedSides
import TerminalPair
import HexFrontier

/-!
# The set identities for the residual boundary of a single parent

Every side of each frustum, including its rim, lies on the closed
remainder. In each traversed parent the exposed part of the parent
boundary is obtained by deleting the relative interiors of just two
terminal quadrangles. These equalities are independent of a manifold
or triangulation assertion about the remainder.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

variable {O} {b : Fin F → Bool} {u : p.Part R.split}

namespace Batch
variable (B : O.Batch u)

def lateral (i : Fin B.size) : Set X :=
  {x | ∃ f : Fin 6, f.val < 4 ∧ x ∈ ((B.hex i).face f).body}

def sides : Set X := ⋃ i, B.lateral i

def exterior : Set X := frontier (p.piece R.split u) \
  {x | ∃ S, B.Terminal S ∧ x ∈ Assembly.relativeInterior S}

#print axioms lateral
#print axioms sides
#print axioms exterior
end Batch

namespace Placed
variable {B : O.Batch u} (h : O.Placed b u B)
include h

theorem lateral_eq (i : Fin B.size) :
    B.rest ∩ (B.hex i).cell.body = B.lateral i := by
  apply Subset.antisymm
  · rintro x ⟨hr,hx⟩
    have hf := (B.rest_inter_cell i).subset ⟨hr,hx⟩
    exact (B.hex i).side_cover (h.caps_disjoint i) hf.2
      (fun a => disjoint_left.mp (h.caps_missing i 4 (Or.inl rfl)) a hr)
      (fun a => disjoint_left.mp (h.caps_missing i 5 (Or.inr rfl)) a hr)
  · rintro x ⟨f,lt,hx⟩
    exact ⟨h.sides_rest i f (by omega) (by omega) hx,(B.hex i).face_sub f hx⟩

theorem sides_eq : B.rest ∩ B.support = B.sides := by
  rw [Batch.support,inter_iUnion,Batch.sides]
  exact congrArg Set.iUnion (funext h.lateral_eq)

theorem rim {i : Fin B.size} {x : X} {f : Fin 6} (endpt : f = 4 ∨ f = 5)
    (mem : x ∈ ((B.hex i).face f).body)
    (miss : x ∉ Assembly.relativeInterior ((B.hex i).face f).body) :
    x ∈ B.lateral i := by
  obtain ⟨g,ne,hg⟩ := (B.hex i).other_face f mem miss
  refine ⟨g,?_,hg⟩
  rcases endpt with rfl|rfl
  · have h5 : g ≠ 5 := by
      rintro rfl
      exact disjoint_left.mp (h.caps_disjoint i) mem hg
    omega
  · have h4 : g ≠ 4 := by
      rintro rfl
      exact disjoint_left.mp (h.caps_disjoint i) hg mem
    omega

theorem exterior_eq :
    B.rest ∩ frontier (p.piece R.split u) = B.exterior := by
  apply Subset.antisymm
  · rintro x ⟨hr,hx⟩
    refine ⟨hx,?_⟩
    rintro ⟨_,⟨i,f,e,rfl,_⟩,hi⟩
    exact disjoint_left.mp (h.caps_missing i f e) hi hr
  · rintro x ⟨hx,keep⟩
    refine ⟨?_,hx⟩
    have hp := (p.piece_compact R.split u).isClosed.frontier_subset hx
    rcases B.rest_cover.subset hp with hr|hs
    · exact hr
    obtain ⟨i,hi⟩ := (B.support_iff x).mp hs
    obtain ⟨f,e,hf,sub⟩ := h.boundary_end i ⟨hi,hx⟩
    have miss : x ∉ Assembly.relativeInterior ((B.hex i).face f).body :=
      fun t => keep ⟨_,⟨i,f,e,rfl,sub⟩,t⟩
    exact ((h.lateral_eq i).symm.subset (h.rim e hf miss)).1

theorem frontier_eq : frontier B.rest = B.exterior ∪ B.sides := by
  rw [B.rest_frontier_eq,h.exterior_eq,h.sides_eq]

theorem cap_pair (pos : 0 < B.size) :
    ∃ D E, Disjoint D E ∧ B.Terminal D ∧ B.Terminal E ∧
      B.support ∩ frontier (p.piece R.split u) = D ∪ E ∧
      B.exterior = frontier (p.piece R.split u) \
        (Assembly.relativeInterior D ∪ Assembly.relativeInterior E) := by
  obtain ⟨D,E,dis,term,trace⟩ := h.terminal_pair pos
  refine ⟨D,E,dis,(term D).mpr (Or.inl rfl),(term E).mpr (Or.inr rfl),trace,?_⟩
  apply congrArg (fun S => frontier (p.piece R.split u) \ S)
  ext x
  constructor
  · rintro ⟨S,hs,hx⟩
    rcases (term S).mp hs with rfl|rfl
    · exact Or.inl hx
    · exact Or.inr hx
  · rintro (hd|he)
    · exact ⟨D,(term D).mpr (Or.inl rfl),hd⟩
    · exact ⟨E,(term E).mpr (Or.inr rfl),he⟩

#print axioms lateral_eq
#print axioms sides_eq
#print axioms rim
#print axioms exterior_eq
#print axioms frontier_eq
#print axioms cap_pair

end Placed
end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
