import TileAlong
import TilePreserved
import TileSides
import TraceAlign

/-!
# The complete reference data for tetrahedral contacts

Each lateral face is specified by the two cap layers and the
intermediate column point. The same tetrahedral cover certifies the
skin, the surviving coarse faces, and the contacts with each frustum.
-/
namespace PolyHex
open Set Cubical Prescribed
namespace TileCert

namespace T0

theorem geometric_skin : filling.HasSkin
    (tetRim false ∪
      lateral (Aperture.corner (TetPassage.entry false)) (Aperture.corner (TetPassage.exit false)) 1) := by
  have h := skin_exact
  rw [skin,traces_append,rim_eq,sides_eq] at h
  exact h

theorem aligned : filling.Along (TetPassage.solid false) :=
  retain_along full_mesh pairs full_eq temp_eq (group := temp) (fun _ h => h) temp_eq

#print axioms geometric_skin
#print axioms aligned
end T0

namespace T1

theorem geometric_skin : filling.HasSkin
    (tetRim true ∪
      lateral (Aperture.corner (TetPassage.entry true)) (Aperture.corner (TetPassage.exit true)) 1) := by
  have h := skin_exact
  rw [skin,traces_append,rim_eq,sides_eq] at h
  exact h

theorem aligned : filling.Along (TetPassage.solid true) :=
  retain_along full_mesh pairs full_eq temp_eq (group := temp) (fun _ h => h) temp_eq

#print axioms geometric_skin
#print axioms aligned
end T1

namespace P0

theorem geometric_skin : filling.HasSkin
    (pyramidRim ∪ ⋃ i : Fin 4, lateral (Turns.layer false i.castSucc)
      (Turns.layer false i.succ) (if i = 0 then 12 else 1)) := by
  have h := skin_exact
  rw [skin,traces_append,rim_eq,sides_eq] at h
  exact h

theorem aligned (j : Fin 4) : filling.Along (Turns.band false j) := by
  have m : Mesh (((cone0 ++ cone1) ++ cone2) ++ cone3) k := full_mesh.right
  rw [← band_one]
  fin_cases j
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone0)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
      (cone0_cert.cover positive (List.cons_ne_nil _ _) m.left.left.left)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone1)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
      (cone1_cert.cover positive (List.cons_ne_nil _ _) m.left.left.right)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone2)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inr h))
      (cone2_cert.cover positive (List.cons_ne_nil _ _) m.left.right)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone3)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inr h)
      (cone3_cert.cover positive (List.cons_ne_nil _ _) m.right)

#print axioms geometric_skin
#print axioms aligned
end P0

namespace P1

theorem geometric_skin : filling.HasSkin
    (pyramidRim ∪ ⋃ i : Fin 4, lateral (Turns.layer true i.castSucc)
      (Turns.layer true i.succ) (if i = 0 then 12 else 1)) := by
  have h := skin_exact
  rw [skin,traces_append,rim_eq,sides_eq] at h
  exact h

theorem aligned (j : Fin 4) : filling.Along (Turns.band true j) := by
  have m : Mesh (((cone0 ++ cone1) ++ cone2) ++ cone3) k := full_mesh.right
  rw [← band_one]
  fin_cases j
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone0)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
      (cone0_cert.cover positive (List.cons_ne_nil _ _) m.left.left.left)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone1)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inl (Or.inr h)))
      (cone1_cert.cover positive (List.cons_ne_nil _ _) m.left.left.right)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone2)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inl (Or.inr h))
      (cone2_cert.cover positive (List.cons_ne_nil _ _) m.left.right)
  · exact retain_along full_mesh pairs full_eq temp_eq (group := cone3)
      (fun _ h => by simp only [temp,List.mem_append]; exact Or.inr h)
      (cone3_cert.cover positive (List.cons_ne_nil _ _) m.right)

#print axioms geometric_skin
#print axioms aligned
end P1

end TileCert

open TileCert in
theorem reference_aligned : ReferenceAligned := by
  constructor
  · rintro (_|_)
    · exact ⟨T0.filling,_,T0.skin_exact,range_subset_iff.mpr T0.entry_ring,
        range_subset_iff.mpr T0.exit_ring,T0.preserve,T0.aligned⟩
    · exact ⟨T1.filling,_,T1.skin_exact,range_subset_iff.mpr T1.entry_ring,
        range_subset_iff.mpr T1.exit_ring,T1.preserve,T1.aligned⟩
  · rintro (_|_)
    · exact ⟨P0.filling,_,P0.skin_exact,range_subset_iff.mpr P0.exit_ring,P0.preserve,P0.aligned⟩
    · exact ⟨P1.filling,_,P1.skin_exact,range_subset_iff.mpr P1.exit_ring,P1.preserve,P1.aligned⟩

#print axioms reference_aligned
end PolyHex
