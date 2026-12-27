import ReferenceRational

/-!
# A single residual reference cover with all recorded side facets

Use the geometric description of the certified skin, keeping the same
cover for the rings, untouched faces, lateral contacts, and rational data.
-/
namespace PolyHex.MirrorBand
open Set Prescribed Cubical TileCert
noncomputable section

def tetra_skin (m : Bool) : Set (Set X) :=
  tetRim m ∪ lateral (Aperture.corner (TetPassage.entry m)) (Aperture.corner (TetPassage.exit m)) 1

def turn_skin (b : Bool) : Set (Set X) :=
  pyramidRim ∪ ⋃ j : Fin 4,
    lateral (Turns.layer b j.castSucc) (Turns.layer b j.succ) (if j = 0 then 12 else 1)

theorem tetra_cover (m : Bool) :
    ∃ C : TetCover (if m then 26 else 25)
        (closure (interior (Tet TetPassage.v) \ TetPassage.solid m)),
      C.Rational ∧ C.HasSkin (tetra_skin m) ∧ C.Preserve (Tet TetPassage.v) ∧
      C.Along (TetPassage.solid m) := by
  cases m
  · exact ⟨T0.filling,retain_rational T0.full_mesh T0.pairs T0.full_eq T0.temp_eq,
      T0.geometric_skin,T0.preserve,T0.aligned⟩
  · exact ⟨T1.filling,retain_rational T1.full_mesh T1.pairs T1.full_eq T1.temp_eq,
      T1.geometric_skin,T1.preserve,T1.aligned⟩

theorem turn_cover (b : Bool) :
    ∃ C : TetCover (if b then 81 else 102)
        (closure (interior Turns.roof \ ⋃ i, Turns.band b i)),
      C.Rational ∧ C.HasSkin (turn_skin b) ∧ C.Preserve Turns.roof ∧
      ∀ j, C.Along (Turns.band b j) := by
  cases b
  · exact ⟨P0.filling,retain_rational P0.full_mesh P0.pairs P0.full_eq P0.temp_eq,
      P0.geometric_skin,P0.preserve,P0.aligned⟩
  · exact ⟨P1.filling,retain_rational P1.full_mesh P1.pairs P1.full_eq P1.temp_eq,
      P1.geometric_skin,P1.preserve,P1.aligned⟩

theorem tetra_rings (m) :
    range (Aperture.ring (TetPassage.entry m)) ∪ range (Aperture.ring (TetPassage.exit m))
      ⊆ tetra_skin m := by
  rintro _ (h|h)
  · exact Or.inl (Or.inl (Or.inr h))
  · exact Or.inl (Or.inr h)

theorem turn_rings (b) : range (Aperture.ring Turns.exitTri) ⊆ turn_skin b :=
  fun _ h => Or.inl (Or.inr h)

#print axioms tetra_cover
#print axioms turn_cover
#print axioms tetra_rings
#print axioms turn_rings
end
end PolyHex.MirrorBand
