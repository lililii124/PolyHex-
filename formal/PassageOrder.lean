import FacetTransport
import Frame

/-!
# Ordering an actual tetrahedron for the two reference passages

The two omitted vertices determine slots 3 and 2. If the mark stays
on the common edge, it determines slot 0 as well. If the mark moves,
the incoming and outgoing marks are precisely slots 2 and 3.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {w : Fin 4 → X} {S T : Set X}

theorem tet_permute (w : Fin 4 → X) (σ : Equiv.Perm (Fin 4)) :
    Tet (w ∘ σ) = Tet w := by
  rw [Tet,Tet,range_comp,σ.surjective.range_eq,image_univ]

theorem opposite_permute (w : Fin 4 → X) (σ : Equiv.Perm (Fin 4)) (k : Fin 4) :
    opposite (w ∘ σ) k = opposite w (σ k) := by
  unfold opposite
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨i,⟨_,ne⟩,rfl⟩
    exact ⟨σ i,⟨mem_univ _,fun eq => ne (σ.injective eq)⟩,rfl⟩
  · rintro ⟨i,⟨_,ne⟩,rfl⟩
    refine ⟨σ.symm i,⟨mem_univ _,?_⟩,congrArg w (σ.apply_symm_apply _)⟩
    exact fun eq => ne ((σ.apply_symm_apply i).symm.trans (congrArg σ eq))

private theorem face_slots {a b : Fin 4} (ne : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = a ∧ σ 2 = b := by
  let ρ := Equiv.swap 3 a
  have ha : ρ 3 = a := Equiv.swap_apply_left _ _
  have avoid : 3 ≠ ρ.symm b := fun h =>
    ne (ha.symm.trans ((congrArg ρ h).trans (ρ.apply_symm_apply b)))
  refine ⟨(Equiv.swap 2 (ρ.symm b)).trans ρ,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 2) avoid]
    exact ha
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,ρ.apply_symm_apply]

private theorem mark_slot {a b k : Fin 4} (ne : a ≠ b) (ka : k ≠ a) (kb : k ≠ b) :
    ∃ σ : Equiv.Perm (Fin 4), σ 3 = a ∧ σ 2 = b ∧ σ 0 = k := by
  obtain ⟨ρ,ha,hb⟩ := face_slots ne
  have avoid {i j : Fin 4} (h : ρ i = j) (diff : k ≠ j) : i ≠ ρ.symm k :=
    fun eq => diff ((ρ.apply_symm_apply k).symm.trans ((congrArg ρ eq.symm).trans h))
  refine ⟨(Equiv.swap 0 (ρ.symm k)).trans ρ,?_,?_,?_⟩
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Fin 4) ≠ 0)
      (avoid ha ka),ha]
  · rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 4) ≠ 0)
      (avoid hb kb),hb]
  · rw [Equiv.trans_apply,Equiv.swap_apply_left,ρ.apply_symm_apply]

/-- A relabeling realizes either the ordered triangles 012 and 013,
    or the ordered triangles 201 and 301. -/
theorem passage_order (hw : AffineIndependent ℝ w)
    (s : Facet (Tet w) S) (t : Facet (Tet w) T) (ne : S ≠ T)
    {x : Mark S} {y : Mark T} (pair : PairedMark x y) :
    ∃ σ : Equiv.Perm (Fin 4), AffineIndependent ℝ (w ∘ σ) ∧
      Tet (w ∘ σ) = Tet w ∧ S = opposite (w ∘ σ) 3 ∧ T = opposite (w ∘ σ) 2 ∧
      ((x.val = (w ∘ σ) 0 ∧ y.val = (w ∘ σ) 0) ∨
       (x.val = (w ∘ σ) 2 ∧ y.val = (w ∘ σ) 3)) := by
  obtain ⟨a,rfl,_⟩ := (tet_facet_iff hw S).mp s
  obtain ⟨b,rfl,_⟩ := (tet_facet_iff hw T).mp t
  have ab : a ≠ b := fun h => ne (congrArg (opposite w) h)
  obtain ⟨k,hk⟩ := ((opposite_marks hw a).subset x.property).1
  rcases pair with eq | ⟨out,back⟩
  · have ka : k ≠ a := (opposite_vertex hw k a).mp (hk.symm ▸ x.property.1)
    have kb : k ≠ b := (opposite_vertex hw k b).mp ((hk.trans eq).symm ▸ y.property.1)
    obtain ⟨σ,ha,hb,hzero⟩ := mark_slot ab ka kb
    refine ⟨σ,hw.comp_embedding σ.toEmbedding,tet_permute w σ,?_,?_,Or.inl ?_⟩
    · rw [opposite_permute,ha]
    · rw [opposite_permute,hb]
    · rw [Function.comp_apply,hzero,hk,eq]
      exact ⟨rfl,rfl⟩
  · obtain ⟨l,hl⟩ := ((opposite_marks hw b).subset y.property).1
    have kb : k = b := by_contra (fun h => out (hk ▸ (opposite_vertex hw k b).mpr h))
    have la : l = a := by_contra (fun h => back (hl ▸ (opposite_vertex hw l a).mpr h))
    obtain ⟨σ,ha,hb⟩ := face_slots ab
    refine ⟨σ,hw.comp_embedding σ.toEmbedding,tet_permute w σ,?_,?_,Or.inr ?_⟩
    · rw [opposite_permute,ha]
    · rw [opposite_permute,hb]
    · rw [Function.comp_apply,Function.comp_apply,hb,ha]
      exact ⟨hk.symm.trans (congrArg w kb),hl.symm.trans (congrArg w la)⟩

theorem passage_frame (hw : AffineIndependent ℝ w)
    (s : Facet (Tet w) S) (t : Facet (Tet w) T) (ne : S ≠ T)
    {x : Mark S} {y : Mark T} (pair : PairedMark x y)
    (u : X → ℝ) (hu : ∀ z, 0 < u z) :
    ∃ σ : Equiv.Perm (Fin 4), AffineIndependent ℝ (w ∘ σ) ∧
      Tet (w ∘ σ) = Tet w ∧ S = opposite (w ∘ σ) 3 ∧ T = opposite (w ∘ σ) 2 ∧
      ((x.val = (w ∘ σ) 0 ∧ y.val = (w ∘ σ) 0) ∨
       (x.val = (w ∘ σ) 2 ∧ y.val = (w ∘ σ) 3)) ∧
      ∃ e : Projection.H ≃ₗ[ℝ] Projection.H,
        Frame.Realizes e.toLinearMap Frame.referenceTetra (w ∘ σ) (fun i => u ((w ∘ σ) i)) := by
  obtain ⟨σ,ind,body,first,last,marks⟩ := passage_order hw s t ne pair
  exact ⟨σ,ind,body,first,last,marks,Frame.from_reference_tetra _ ind _ (fun i => hu _)⟩

#print axioms tet_permute
#print axioms opposite_permute
#print axioms passage_order
#print axioms passage_frame

end PolyHex.Prescribed
