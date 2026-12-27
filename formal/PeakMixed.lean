import PeakExclusion
import PeakLateral

/-!
# Contacts between merged pyramids and the remaining tetrahedra

A contact on a constituent half of the pyramid misses at least one
endpoint of the original base diagonal. It therefore lies in a lateral
face of that half which is also a face of the whole pyramid.
-/

namespace PolyHex.Prescribed
open Cubical Set

private theorem adjacent_ex (g : Quad) (i j : Fin 4) (h : i+1 = j ∨ j+1 = i) :
    IsExtreme ℝ g.body (segment ℝ (g.v i) (g.v j)) := by
  rcases h with e|e
  · subst j
    exact g.sides i
  · subst i
    rw [segment_symm]
    exact g.sides j

private theorem half_edge (g : Quad) (i j : Fin 4) (side : j = i+1 ∨ j = i+3)
    {C : Set X} (cc : Convex ℝ C)
    (ex : IsExtreme ℝ (convexHull ℝ {g.v i,g.v j,g.v (i+2)})
      (convexHull ℝ {g.v i,g.v j,g.v (i+2)} ∩ C))
    (miss : ¬ segment ℝ (g.v i) (g.v (i+2)) ⊆ C) :
    ∃ E, Convex ℝ E ∧ IsExtreme ℝ g.body E ∧
      E ⊆ convexHull ℝ {g.v i,g.v j,g.v (i+2)} ∧
      convexHull ℝ {g.v i,g.v j,g.v (i+2)} ∩ C ⊆ E := by
  have key := (by decide : ∀ i j : Fin 4, j = i+1 ∨ j = i+3 →
    (i+1 = j ∨ j+1 = i) ∧ (j+1 = i+2 ∨ i+2+1 = j)) i j side
  have gen := PyramidFaces.generated_by_vertices ((convex_convexHull ℝ _).inter cc) ex
  by_cases hit : g.v i ∈ C
  · have out : g.v (i+2) ∉ C := fun h => miss (cc.segment_subset hit h)
    refine ⟨_,convex_segment _ _,adjacent_ex g _ _ key.1,?_,?_⟩
    · rw [← convexHull_pair]
      apply convexHull_mono
      simp [insert_subset_iff]
    · rw [gen,← convexHull_pair]
      apply convexHull_mono
      rintro x ⟨(e|e|e),_,hx⟩
      · exact Or.inl e
      · exact Or.inr e
      · exact (out (e ▸ hx)).elim
  · refine ⟨_,convex_segment _ _,adjacent_ex g _ _ key.2,?_,?_⟩
    · rw [← convexHull_pair]
      exact convexHull_mono (subset_insert _ _)
    · rw [gen,← convexHull_pair]
      apply convexHull_mono
      rintro x ⟨(e|hx),_,xc⟩
      · exact (hit (e ▸ xc)).elim
      · exact hx

namespace Peaks
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

theorem half_side (f : Fin F) (i : Fin U) (h : p.Free i) (b : Bool) :
    ∃ E, Convex ℝ E ∧ IsExtreme ℝ (Q.quad f).body E ∧ E ⊆ Q.triangle diag (f,b) ∧
      Q.triangle diag (f,b) ∩ Tet (r.vertices i) ⊆ E := by
  let k := Grid.diagStart (diag f)
  let j : Fin 4 := if b then k+3 else k+1
  have side : j = k+1 ∨ j = k+3 := by cases b <;> simp [j]
  exact half_edge (Q.quad f) k j side (convex_convexHull ℝ _) (r.trace_other i (f,b))
    (fun sub => p.no_diag f i h (sub (Q.diag_mem diag f)))

theorem exposed_half (f : Fin F) (i : Fin U) (h : p.Free i) (b : Bool) :
    IsExtreme ℝ (peak (z f) (Q.quad f).body)
      (peak (z f) (Q.triangle diag (f,b)) ∩ Tet (r.vertices i)) := by
  obtain ⟨E,cv,ext,sub,onSide⟩ := p.half_side f i h b
  obtain ⟨j,eq⟩ := p.base f (mem_univ f) b
  have hit := r.contact j i
  have cc : Convex ℝ (Tet (r.vertices j) ∩ Tet (r.vertices i)) :=
    (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
  rw [eq] at hit cc
  have side : peak (z f) (Q.triangle diag (f,b)) ∩ Tet (r.vertices i) ⊆ peak (z f) E := by
    rw [PyramidFaces.generated_by_vertices cc hit]
    apply convexHull_mono
    rintro x ⟨(e|base),_,hx⟩
    · exact Or.inl e
    · exact Or.inr (onSide ⟨base,hx⟩)
  exact ((Q.quad f).peak_lateral (p.full (mem_univ f)) cv ext).trans
    (hit.mono (convexHull_mono (insert_subset_insert sub)) side)

/-- Both directions are necessary, including when the contact is empty,
    an isolated vertex, or a whole geometric edge. -/
theorem mixed (f : Fin F) (i : Fin U) (h : p.Free i) :
    IsExtreme ℝ (peak (z f) (Q.quad f).body)
      (peak (z f) (Q.quad f).body ∩ Tet (r.vertices i)) ∧
    IsExtreme ℝ (Tet (r.vertices i))
      (Tet (r.vertices i) ∩ peak (z f) (Q.quad f).body) := by
  have join {x : X} {b : Bool} (m : x ∈ peak (z f) (Q.triangle diag (f,b))) :
      x ∈ peak (z f) (Q.quad f).body := (peak_quad Q diag f (z f) x).mpr ⟨b,m⟩
  refine ⟨⟨inter_subset_left,?_⟩,⟨inter_subset_left,?_⟩⟩
  · intro x hx y hy u hu seg
    obtain ⟨b,hb⟩ := (peak_quad Q diag f (z f) u).mp hu.1
    obtain ⟨l,m⟩ := (p.exposed_half f i h b).2 hx hy ⟨hb,hu.2⟩ seg
    exact ⟨⟨hx,l.2⟩,hy,m.2⟩
  · intro x hx y hy u hu seg
    obtain ⟨b,hb⟩ := (peak_quad Q diag f (z f) u).mp hu.2
    obtain ⟨j,eq⟩ := p.base f (mem_univ f) b
    obtain ⟨l,m⟩ := (r.contact i j).2 hx hy ⟨hu.1,eq.symm.subset hb⟩ seg
    exact ⟨⟨hx,join (eq.subset l.2)⟩,hy,join (eq.subset m.2)⟩

#print axioms half_side
#print axioms exposed_half
#print axioms mixed

end Peaks
end PolyHex.Prescribed
