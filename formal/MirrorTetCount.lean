import MirrorTetStandard

/-!
# Forty distinct boundary facets

Numbering the two reflected copies of the twenty upper panels is
injective, and a positive chart preserves this injectivity.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

variable {s : Fin 3 → ℝ} (hs : ∀ k, 0 < s k)
  (p : Fin 4 → X) (hp : AffineIndependent ℝ p) (w : Fin 4 → ℝ) (hw : ∀ k, 0 < w k)

def outer (t : Bool × (Σ k, pieces k)) :=
  imagePanel (top hs) p hp w hw t.1 t.2.1 t.2.2

theorem outer_exact (S : Set X) :
    ((realize hs p hp w hw).HasFacet S ∧ S ⊆ frontier (Tet p)) ↔
      S ∈ range (outer hs p hp w hw) := by
  refine (fill86_exact (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs)
    total p hp w hw S).trans ?_
  exact ⟨fun ⟨b,k,a,h⟩ => ⟨⟨b,k,a⟩,h.symm⟩,fun ⟨⟨b,k,a⟩,h⟩ => ⟨b,k,a,h.symm⟩⟩

theorem outer_injective : Function.Injective (outer hs p hp w hw) := by
  have incl (b k a) : display (top hs) b k a ⊆ flat '' solid P :=
    ((standardPanels hs).cap b ⟨k,a⟩).1.2.2.2.1.trans
      ((standardPanels hs).mesh.subset (.inl (b,false,⟨k,a⟩)))
  have inj := Projection.injOn_of_homogeneous (chart p hp w hw).injective
    (chart_positive p hp w hw)
  rintro ⟨b,k,a⟩ ⟨c,l,d⟩ eq
  exact display_distinct (top hs) (cuts s) (cuts_inside hs) (top_side hs) (top_trace hs)
    ((inj.image_eq_image_iff (incl b k a) (incl c l d)).mp eq)

theorem forty :
    {S | (realize hs p hp w hw).HasFacet S ∧ S ⊆ frontier (Tet p)}.ncard = 40 := by
  have eq : {S | (realize hs p hp w hw).HasFacet S ∧ S ⊆ frontier (Tet p)} =
      range (outer hs p hp w hw) := Set.ext (outer_exact hs p hp w hw)
  rw [eq,← image_univ,ncard_image_of_injective _ (outer_injective hs p hp w hw),
    ncard_univ,display_count total]

#print axioms outer_exact
#print axioms outer_injective
#print axioms forty
end
end PolyHex.MirrorTet
