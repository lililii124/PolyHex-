import MappedRest
import ProjectFaces

/-!
# Boundary facets of a tetrahedral cover in a projective chart

The boundary is specified as a set of facets of the covering cells.
Each facet meets every cell in a common extreme subset. A positive
change of chart preserves the full boundary and the cell witnessing
each facet, including for a closed remainder.
-/
namespace PolyHex.TetCover
open Set Prescribed Projection

def HasSkin {n : ℕ} {R : Set X} (C : TetCover n R) (S : Set (Set X)) : Prop :=
  frontier R = ⋃₀ S ∧ ∀ W ∈ S, ∃ i, Facet (Tet (C.v i)) W

variable {n : ℕ} {R s U W : Set X} {S : Set (Set X)}

theorem HasSkin.contact {C : TetCover n R} (h : C.HasSkin S) (hw : W ∈ S) (i : Fin n) :
    IsExtreme ℝ W (W ∩ Tet (C.v i)) ∧ IsExtreme ℝ (Tet (C.v i)) (W ∩ Tet (C.v i)) := by
  obtain ⟨j,hj⟩ := h.2 W hw
  have face := hj.1.2.2.2
  have both := face.inter (C.meet j i)
  rw [← inter_assoc,inter_eq_self_of_subset_left face.1] at both
  exact ⟨both.mono face.1 inter_subset_left,
    (C.meet i j).trans (both.mono inter_subset_right (subset_inter inter_subset_right both.1))⟩

theorem HasSkin.map {C : TetCover n R} (h : C.HasSkin S) (e : H ≃ₗ[ℝ] H)
    (hp : PositiveOn e.toLinearMap s) (hR : R ⊆ s) (hr : IsCompact R) :
    (C.map e hp hR).HasSkin ((fun W => F e.toLinearMap '' W) '' S) := by
  have pos : PositiveOn e.toLinearMap R := fun _ hx => hp (hR hx)
  constructor
  · rw [← image_frontier e pos hr,h.1,image_sUnion]
  · rintro _ ⟨W,hw,rfl⟩
    obtain ⟨i,hi⟩ := h.2 W hw
    refine ⟨i,?_⟩
    rw [C.map_tet]
    have cell : PositiveOn e.toLinearMap (Tet (C.v i)) := fun _ hx => pos (C.subset i hx)
    exact (image_facet_iff cell (injOn_of_homogeneous e.injective cell)
      (convex_convexHull ℝ _) hi.1.2.2.2.1).mpr hi

theorem HasSkin.mapRest {C : TetCover n (closure (interior s \ U))} (h : C.HasSkin S)
    (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s) (hU : U ⊆ s) :
    (C.mapRest e hp hs hU).HasSkin ((fun W => F e.toLinearMap '' W) '' S) := by
  have sub : closure (interior s \ U) ⊆ s :=
    closure_minimal (diff_subset.trans interior_subset) hs.isClosed
  have skin := h.map e hp sub (hs.of_isClosed_subset isClosed_closure sub)
  exact ⟨(congrArg frontier (image_rest e hp hs hU)).symm.trans skin.1,skin.2⟩

#print axioms HasSkin
#print axioms HasSkin.contact
#print axioms HasSkin.map
#print axioms HasSkin.mapRest

end PolyHex.TetCover
