import FanHeight

/-! Independent triples in a generating point set. -/
namespace PolyHex.Prescribed
open Cubical Set

theorem collinear_of_span {U V : Set X} (c : Collinear ℝ V)
    (s : U ⊆ affineSpan ℝ V) : Collinear ℝ U := by
  have h := AffineSubspace.direction_le (affineSpan_le.mpr s)
  rw [direction_affineSpan,direction_affineSpan] at h
  exact collinear_iff_finrank_le_one.mpr ((Submodule.finrank_mono h).trans c.finrank_le_one)

theorem three_sites {V : Set X} (full : ¬ Collinear ℝ V) :
    ∃ t : Fin 3 → X, AffineIndependent ℝ t ∧ range t ⊆ V := by
  obtain ⟨x,hx⟩ : V.Nonempty := Set.nonempty_iff_ne_empty.mpr (fun e => by
    rw [e] at full
    exact full (collinear_empty ℝ X))
  obtain ⟨y,hy,ne⟩ : ∃ y ∈ V, x ≠ y := by
    by_contra! h
    exact full ((collinear_singleton ℝ x).subset (fun z hz => (h z hz).symm))
  have miss : ¬ V ⊆ (affineSpan ℝ ({x,y} : Set X) : Set X) :=
    fun s => full (collinear_of_span (collinear_pair ℝ x y) s)
  obtain ⟨z,hz,out⟩ := Set.not_subset.mp miss
  refine ⟨![x,y,z],affineIndependent_iff_not_collinear_set.mpr (fun c => out
    (c.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne)),?_⟩
  rintro _ ⟨i,rfl⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

#print axioms collinear_of_span
#print axioms three_sites
end PolyHex.Prescribed
