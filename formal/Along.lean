import MappedRest

/-!
# The tetrahedral side of a contact

The other body can be a whole frustum, so the intersection need not
be a face of that body.
-/
namespace PolyHex.TetCover
open Set Prescribed Projection
variable {n : ℕ} {R s U B : Set X}

def Along (C : TetCover n R) (B : Set X) : Prop :=
  ∀ i, IsExtreme ℝ (Tet (C.v i)) (Tet (C.v i) ∩ B)

theorem Along.map {C : TetCover n R} (h : C.Along B)
    (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s) (hR : R ⊆ s) (sub : B ⊆ s) :
    (C.map e hp hR).Along (F e.toLinearMap '' B) := by
  intro i
  have inj := injOn_of_homogeneous e.injective hp
  have tc := (C.subset i).trans hR
  have pos : PositiveOn e.toLinearMap (Tet (C.v i)) := fun _ hx => hp (tc hx)
  rw [C.map_tet, ← inj.image_inter tc sub]
  exact (image_isExtreme_iff pos (inj.mono tc) (convex_convexHull ℝ _) inter_subset_left).mpr (h i)

theorem Along.mapRest {C : TetCover n (closure (interior s \ U))} (h : C.Along B)
    (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s)
    (hU : U ⊆ s) (sub : B ⊆ s) :
    (C.mapRest e hp hs hU).Along (F e.toLinearMap '' B) :=
  h.map e hp (closure_minimal (diff_subset.trans interior_subset) hs.isClosed) sub

#print axioms Along
#print axioms Along.map
#print axioms Along.mapRest
end PolyHex.TetCover
