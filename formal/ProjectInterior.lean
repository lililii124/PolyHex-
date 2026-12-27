import ProjectionMesh

/-!
# Interiors and frontiers under invertible projective coordinates

The positive domains of a homogeneous equivalence and of its inverse
are open. Each restriction to these domains maps open sets to open
sets, so ambient interiors commute with the change of chart even for
nonconvex sets. Compactness rules out additional boundary points.
-/
namespace PolyHex.Projection
open Set
open RealWeights (lift lift_last lift_coord)

theorem continuous_D (M : Hom) : Continuous (D M) := by
  have h : Continuous lift := by
    apply continuous_pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Continuous (fun x : X => lift x 3)
      simp only [lift_last]
      exact continuous_const
    · simp only [lift_coord]
      exact continuous_apply j
  exact (continuous_apply (3 : Fin 4)).comp (M.continuous_on_pi.comp h)

theorem positive_region_open (M : Hom) : IsOpen {x | 0 < D M x} :=
  isOpen_lt continuous_const (continuous_D M)

variable (e : H ≃ₗ[ℝ] H) {s : Set X}

theorem image_positive_preimage (hp : PositiveOn e.toLinearMap s) :
    F e.toLinearMap '' s =
      {y | 0 < D e.symm.toLinearMap y} ∩ F e.symm.toLinearMap ⁻¹' s := by
  have back : Function.LeftInverse e.symm.toLinearMap e.toLinearMap :=
    e.symm_apply_apply
  have forth : Function.LeftInverse e.toLinearMap e.symm.toLinearMap :=
    e.apply_symm_apply
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    refine ⟨inverse_positive back hp (mem_image_of_mem _ hx),?_⟩
    rwa [mem_preimage,(inverse_chart back (hp hx)).2]
  · intro y hy
    exact ⟨_,hy.2,(inverse_chart forth hy.1).2⟩

theorem isOpen_image (hp : PositiveOn e.toLinearMap s) (hs : IsOpen s) :
    IsOpen (F e.toLinearMap '' s) := by
  rw [image_positive_preimage e hp]
  have pos : PositiveOn e.symm.toLinearMap {y | 0 < D e.symm.toLinearMap y} := fun _ h => h
  exact (continuousOn_F pos).isOpen_inter_preimage (positive_region_open _) hs

theorem image_interior_subset (hp : PositiveOn e.toLinearMap s) :
    F e.toLinearMap '' interior s ⊆ interior (F e.toLinearMap '' s) :=
  interior_maximal (image_mono interior_subset)
    (isOpen_image e (fun _ h => hp (interior_subset h)) isOpen_interior)

theorem image_interior (hp : PositiveOn e.toLinearMap s) :
    F e.toLinearMap '' interior s = interior (F e.toLinearMap '' s) := by
  have back : Function.LeftInverse e.symm.toLinearMap e.toLinearMap :=
    e.symm_apply_apply
  have forth : Function.LeftInverse e.toLinearMap e.symm.toLinearMap :=
    e.apply_symm_apply
  have hp' := inverse_positive back hp
  have sub := image_interior_subset e.symm hp'
  rw [inverse_image back hp] at sub
  refine Subset.antisymm (image_interior_subset e hp) ?_
  intro y hy
  exact ⟨_,sub (mem_image_of_mem _ hy),(inverse_chart forth (hp' (interior_subset hy))).2⟩

theorem mem_interior_iff (hp : PositiveOn e.toLinearMap s) {x : X} (hx : x ∈ s) :
    F e.toLinearMap x ∈ interior (F e.toLinearMap '' s) ↔ x ∈ interior s := by
  rw [← image_interior e hp]
  exact (injOn_of_homogeneous e.injective hp).mem_image_iff interior_subset hx

theorem interior_nonempty_iff (hp : PositiveOn e.toLinearMap s) :
    (interior (F e.toLinearMap '' s)).Nonempty ↔ (interior s).Nonempty := by
  rw [← image_interior e hp,image_nonempty]

theorem image_frontier (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s) :
    F e.toLinearMap '' frontier s = frontier (F e.toLinearMap '' s) := by
  have closed := (hs.image_of_continuousOn (continuousOn_F hp)).isClosed
  rw [hs.isClosed.frontier_eq,closed.frontier_eq,
    (injOn_of_homogeneous e.injective hp).image_diff,
    inter_eq_self_of_subset_right interior_subset,image_interior e hp]

theorem mem_frontier_iff (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s)
    {x : X} (hx : x ∈ s) :
    F e.toLinearMap x ∈ frontier (F e.toLinearMap '' s) ↔ x ∈ frontier s := by
  rw [← image_frontier e hp hs]
  exact (injOn_of_homogeneous e.injective hp).mem_image_iff hs.isClosed.frontier_subset hx

#print axioms continuous_D
#print axioms positive_region_open
#print axioms image_positive_preimage
#print axioms isOpen_image
#print axioms image_interior_subset
#print axioms image_interior
#print axioms mem_interior_iff
#print axioms interior_nonempty_iff
#print axioms image_frontier
#print axioms mem_frontier_iff

end PolyHex.Projection
