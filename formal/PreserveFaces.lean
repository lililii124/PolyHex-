import MappedSkin

/-! A coarse face that survives intact is a face of a retained tetrahedron. -/
namespace PolyHex.TetCover
open Set Prescribed Projection
variable {n : ℕ} {R s U : Set X}

def Preserve (C : TetCover n R) (P : Set X) : Prop :=
  ∀ W : Set X, Convex ℝ W → IsExtreme ℝ P W → W ⊆ R →
    ∃ i, IsExtreme ℝ (Tet (C.v i)) W

theorem Preserve.map {C : TetCover n R} (h : C.Preserve s)
    (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s) (hR : R ⊆ s)
    (cv : Convex ℝ s) : (C.map e hp hR).Preserve (F e.toLinearMap '' s) := by
  intro W wc we ws
  have inj := injOn_of_homogeneous e.injective hp
  obtain ⟨V,⟨vc,ve,rfl⟩,_⟩ := face_preimage hp inj cv wc we
  have sub : V ⊆ R := by
    intro x hx
    obtain ⟨y,hy,eq⟩ := ws (mem_image_of_mem _ hx)
    exact inj (hR hy) (ve.1 hx) eq ▸ hy
  obtain ⟨i,hi⟩ := h V vc ve sub
  refine ⟨i,?_⟩
  rw [C.map_tet]
  have p : PositiveOn e.toLinearMap (Tet (C.v i)) :=
    fun _ hx => hp (hR (C.subset i hx))
  exact (image_isExtreme_iff p (injOn_of_homogeneous e.injective p)
    (convex_convexHull ℝ _) hi.1).mpr hi

theorem Preserve.mapRest {C : TetCover n (closure (interior s \ U))} (h : C.Preserve s)
    (e : H ≃ₗ[ℝ] H) (hp : PositiveOn e.toLinearMap s) (hs : IsCompact s)
    (hU : U ⊆ s) (cv : Convex ℝ s) :
    (C.mapRest e hp hs hU).Preserve (F e.toLinearMap '' s) := by
  intro W wc we ws
  have sub : closure (interior s \ U) ⊆ s :=
    closure_minimal (diff_subset.trans interior_subset) hs.isClosed
  exact h.map e hp sub cv W wc we (ws.trans (image_rest e hp hs hU).symm.subset)

#print axioms Preserve
#print axioms Preserve.map
#print axioms Preserve.mapRest
end PolyHex.TetCover
