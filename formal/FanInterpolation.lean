import TrianglePlanes

/-!
# Affine interpolation in the plane of a triangle

Three independent points in a triangle determine its affine plane. We
extend scalars from that plane to the ambient space using the homogeneous
basis of a tetrahedron containing the prescribed three points.
-/
namespace PolyHex.Prescribed
open Set Cubical
open TrianglePlanes

theorem plane_sub {s t : Fin 3 → X} (it : AffineIndependent ℝ t)
    (sub : range t ⊆ Tri s) : Tri s ⊆ affineSpan ℝ (range t) := by
  have incl := affineSpan_mono ℝ sub
  have same : affineSpan ℝ (range t) = affineSpan ℝ (Tri s) := by
    by_contra ne
    have strict := AffineSubspace.direction_lt_of_nonempty (lt_of_le_of_ne incl ne)
      ((affineSpan_nonempty ℝ).mpr (range_nonempty t))
    have k := Submodule.finrank_lt_finrank_of_lt strict
    rw [Tri, affineSpan_convexHull, direction_affineSpan, direction_affineSpan,
      it.finrank_vectorSpan (n:=2) (Fintype.card_fin 3)] at k
    exact k.not_le (finrank_vectorSpan_range_le ℝ s (n:=2) (Fintype.card_fin 3))
  rw [same]
  exact subset_affineSpan ℝ _

theorem interpolation_basis {t : Fin 3 → X} (ht : AffineIndependent ℝ t) :
    ∃ b : Fin 3 → (X →ᵃ[ℝ] ℝ), ∀ i j, b i (t j) = if j = i then 1 else 0 := by
  obtain ⟨z,_,ind⟩ := fourth t ht
  refine ⟨fun i => (L ind i.succ).toAffineMap - AffineMap.const ℝ X (d ind i.succ),?_⟩
  intro i j
  change L ind i.succ (t j) - d ind i.succ = _
  rw [equation]
  simpa only [Fin.cons_succ, Fin.succ_inj] using bary_vertex ind j.succ i.succ

theorem interpolate {t : Fin 3 → X} (ht : AffineIndependent ℝ t) (w : Fin 3 → ℝ) :
    ∃ f : X →ᵃ[ℝ] ℝ, ∀ j, f (t j) = w j := by
  obtain ⟨b,hb⟩ := interpolation_basis ht
  refine ⟨w 0 • b 0 + w 1 • b 1 + w 2 • b 2,?_⟩
  intro j
  change w 0 * b 0 (t j) + w 1 * b 1 (t j) + w 2 * b 2 (t j) = w j
  fin_cases j <;> simp (config := {decide := true}) [hb]

theorem interpolate_exists {t : Fin 3 → X} (it : AffineIndependent ℝ t) (h : X → ℝ) :
    ∃ f : X →ᵃ[ℝ] ℝ, ∀ i, f (t i) = h (t i) :=
  interpolate it (h ∘ t)

#print axioms plane_sub
#print axioms interpolation_basis
#print axioms interpolate
#print axioms interpolate_exists

end PolyHex.Prescribed
