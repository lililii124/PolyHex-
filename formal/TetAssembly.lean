import TetRoute
import TetPlanes
import HexCertificate

/-!
# A certified solid hexahedron for each tetrahedral passage

The stack on the two reference apertures is transported by the same
invertible projective chart as its parent. Its two recorded cap faces
are precisely the route openings in the actual geometry.
-/
namespace PolyHex
open Set Cubical Prescribed
noncomputable section

namespace TetPassage

def block (m : Bool) : SolidHex := (Classical.choice (planes m)).certified

theorem block_body (m : Bool) : (block m).cell.body = solid m :=
  HexSupport.stack_body (Aperture.corner (entry m)) (Aperture.corner (exit m))

theorem block_entry (m : Bool) : ((block m).face 4).body = Aperture.cap (entry m) :=
  (Classical.choice (planes m)).bottom

theorem block_exit (m : Bool) : ((block m).face 5).body = Aperture.cap (exit m) :=
  (Classical.choice (planes m)).top

#print axioms block
#print axioms block_body
#print axioms block_entry
#print axioms block_exit
end TetPassage

namespace Prescribed.Peaks.Retained.RouteMarks
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

namespace Passage
variable {i : p.Leftover} {a : R.Next (.inr i)} {T : Set X} {y : Mark T}
  (P : M.Passage A i a y)

theorem block_pos :
    Projection.PositiveOn P.e.toLinearMap (TetPassage.block P.moving).cell.body := by
  rw [TetPassage.block_body]
  exact P.region_pos

def hex : SolidHex := (TetPassage.block P.moving).map P.e P.block_pos

theorem hex_body : P.hex.cell.body = P.region := by
  rw [hex,SolidHex.map_body,TetPassage.block_body]
  rfl

theorem hex_entry : (P.hex.face 4).body = P.start.cap := by
  rw [hex,SolidHex.map_face,TetPassage.block_entry,P.start_cap]

theorem hex_exit : (P.hex.face 5).body = P.finish.cap := by
  rw [hex,SolidHex.map_face,TetPassage.block_exit,P.finish_cap]

theorem hex_corner (c : Corner) :
    P.hex.cell.corner c = HexSupport.stack P.start.corner P.finish.corner c := by
  rw [hex,SolidHex.map_corner,TetPassage.block,HexSupport.Planes.certified_corner]
  unfold HexSupport.stack
  cases h : c.2.2
  · exact (P.start_corner _).symm
  · exact (P.finish_corner _).symm

theorem hex_trace :
    P.hex.cell.body ∩ frontier (p.piece R.split (R.owner (R.port i a))) =
      (P.hex.face 4).body ∪ (P.hex.face 5).body := by
  rw [P.hex_body,P.hex_entry,P.hex_exit,P.region_trace]

#print axioms block_pos
#print axioms hex
#print axioms hex_body
#print axioms hex_entry
#print axioms hex_exit
#print axioms hex_corner
#print axioms hex_trace
end Passage

namespace Openings
variable (O : M.Openings A) (i : p.Leftover) (a : R.Next (.inr i))

theorem stage_hex : ∃ H : SolidHex, H.cell.body = O.stage i a ∧
    (H.face 4).body = (O.outside (R.port i a)).cap ∧ (H.face 5).body = O.turnCap i a := by
  obtain ⟨_,_,P,_,first,last,eq⟩ := O.stage_passage i a
  exact ⟨P.hex,P.hex_body.trans eq,P.hex_entry.trans first,P.hex_exit.trans last⟩

theorem stage_facets :
    Facet (O.stage i a) (O.outside (R.port i a)).cap ∧ Facet (O.stage i a) (O.turnCap i a) := by
  obtain ⟨H,body,first,last⟩ := O.stage_hex i a
  rw [← body,← first,← last]
  exact ⟨H.facet 4,H.facet 5⟩

#print axioms stage_hex
#print axioms stage_facets
end Openings
end Prescribed.Peaks.Retained.RouteMarks
end
end PolyHex
