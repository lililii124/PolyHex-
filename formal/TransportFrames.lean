import PeakSideFacets
import SelectedEdges

/-!
# Common denominators on a path between actual pyramids

The apex is outside the entire base plane, so the first three base
corners and that apex give a projective frame for every pyramid.
The matching of selected base edges then supplies compatible weights
for both ends and for all intervening tetrahedra.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {f g : Fin F}

theorem frame_independent {A : Set (Fin F)} (p : Peaks r A z) (hf : f ∈ A) :
    AffineIndependent ℝ (Frame.framePart (Q.pyramid f (z f))) := by
  let u := halfTriple (Q.quad f) false false
  have outside : z f ∉ affineSpan ℝ (range u) :=
    fun h => p.apex_not_span hf (affineSpan_mono ℝ
      (show range u ⊆ range (Q.quad f).v by
        rintro _ ⟨i,rfl⟩
        exact half_corner _ _ _ i) h)
  have hi := ConeSimplex.independent_cons_of_not_mem
    (half_independent (Q.quad f) false false) outside
  let cycle : Fin 4 ↪ Fin 4 := ⟨fun i => i+1,fun _ _ h => add_right_cancel h⟩
  have rotate : Frame.framePart (Q.pyramid f (z f)) =
      Fin.cons (α := fun _ : Fin 4 => X) (z f) u ∘ cycle := by
    funext i
    fin_cases i <;> rfl
  rw [rotate]
  exact hi.comp_embedding cycle

theorem synchronize (p : Peaks r univ z) (s : Q.Selection) (ne : f ≠ g) :
    ∃ u : X → ℝ, (∀ x, 0 < u x) ∧ s.Fits f (z f) u ∧ s.Fits g (z g) u ∧
      ∀ w : Frame.Four → X, AffineIndependent ℝ w →
        ∃ e : Projection.H ≃ₗ[ℝ] Projection.H,
          Frame.Realizes e.toLinearMap Frame.referenceTetra w (fun i => u (w i)) :=
  s.synchronize ne _ _ (p.frame_independent (mem_univ f)) (p.frame_independent (mem_univ g))

#print axioms frame_independent
#print axioms synchronize

end PolyHex.Prescribed.Peaks
