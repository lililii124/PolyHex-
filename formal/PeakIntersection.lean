import AllPeaks

/-!
# Intersections of paired cones on different quadrilaterals

A shared interior apex would have to be a vertex on both sides. Distinct
apices exclude this. The common face of any two constituent tetrahedra is
therefore supported on the two prescribed triangles alone.
-/

namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {A : Set (Fin F)} {z : Fin F → X}
  {f g : Fin F}

theorem peak_base (v : X) (E : Set X) : E ⊆ peak v E :=
  fun _ hx => subset_convexHull ℝ _ (mem_insert_of_mem _ hx)

theorem peak_quad (Q : Grid K F q) (diag : Fin F → Bool) (f : Fin F) (v : X) (x : X) :
    x ∈ peak v (Q.quad f).body ↔ ∃ b, x ∈ peak v (Q.triangle diag (f,b)) := by
  have ht (b) : Convex ℝ (Q.triangle diag (f,b)) := halfQuad_convex _ _ _
  constructor
  · unfold peak
    rw [← Cone.cone_hull v (Q.quad f).convex]
    rintro (e|seg)
    · exact ⟨false,subset_convexHull ℝ _ (mem_insert_iff.mpr (Or.inl e))⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp seg
    have half : ∃ b, y ∈ Q.triangle diag (f,b) := by
      rw [← halfQuad_union _ (diag f)] at hy
      exact hy.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
    obtain ⟨b,hb⟩ := half
    refine ⟨b,?_⟩
    rw [← Cone.cone_hull v (ht b)]
    exact Or.inr (mem_iUnion₂.mpr ⟨y,hb,hxy⟩)
  · rintro ⟨b,hb⟩
    exact convexHull_mono (insert_subset_insert (halfQuad_subset _ _ _)) hb

namespace Peaks
variable (p : Peaks t A z)
include p

theorem subset (hf : f ∈ A) : peak (z f) (Q.quad f).body ⊆ K := by
  intro x hx
  obtain ⟨b,hb⟩ := (peak_quad Q diag f (z f) x).mp hx
  obtain ⟨i,ei⟩ := p.base f hf b
  exact (t.cover x).mpr ⟨i,ei.symm.subset hb⟩

theorem frontier_eq (hf : f ∈ A) :
    peak (z f) (Q.quad f).body ∩ frontier K = (Q.quad f).body := by
  refine Set.Subset.antisymm ?_ (subset_inter (peak_base _ _) (fun x hx => (Q.skin x).mpr ⟨f,hx⟩))
  rintro x ⟨hx,bd⟩
  obtain ⟨b,hb⟩ := (peak_quad Q diag f (z f) x).mp hx
  obtain ⟨i,ei⟩ := p.base f hf b
  have hit := (t.cone_frontier i (f,b) (p.inside f hf) ei).subset ⟨ei.symm.subset hb,bd⟩
  exact halfQuad_subset _ _ _ hit

theorem apex_out (hf : f ∈ A) (hg : g ∈ A) (ne : f ≠ g) :
    z f ∉ peak (z g) (Q.quad g).body := by
  intro hit
  obtain ⟨c,hc⟩ := (peak_quad Q diag g (z g) (z f)).mp hit
  obtain ⟨i,ei⟩ := p.base f hf false
  obtain ⟨j,ej⟩ := p.base g hg c
  have first := t.cone_apex i (f,false) (p.inside f hf) ei
  have next : z f ∈ range (t.vertices j) :=
    t.toRefined.transfer_vertex (j:=i) first j (ej.symm.subset hc)
  have eq : z f = z g := (t.cone_interior_vertex j (g,c) (p.inside g hg) ej).subset
    ⟨next,p.inside f hf⟩
  exact ne (p.distinct hf hg eq)

theorem half_inter (hf : f ∈ A) (hg : g ∈ A) (ne : f ≠ g) (b c : Bool) :
    peak (z f) (Q.triangle diag (f,b)) ∩ peak (z g) (Q.triangle diag (g,c)) =
      Q.triangle diag (f,b) ∩ Q.triangle diag (g,c) := by
  obtain ⟨i,ei⟩ := p.base f hf b
  obtain ⟨j,ej⟩ := p.base g hg c
  refine Set.Subset.antisymm ?_ (inter_subset_inter (peak_base _ _) (peak_base _ _))
  have cv : Convex ℝ (Tet (t.vertices i) ∩ Tet (t.vertices j)) :=
    (convex_convexHull ℝ _).inter (convex_convexHull ℝ _)
  have ex := t.contact i j
  rw [ei,ej] at cv ex
  have gen := PyramidFaces.generated_by_vertices cv ex
  have left : peak (z f) (Q.triangle diag (f,b)) ∩ peak (z g) (Q.triangle diag (g,c)) ⊆
      Q.triangle diag (f,b) := by
    rw [gen]
    apply convexHull_min _ (show Convex ℝ (Q.triangle diag (f,b)) from halfQuad_convex _ _ _)
    rintro x ⟨(e|base),_,h⟩
    · exact (p.apex_out hf hg ne (e ▸ (peak_quad Q diag g (z g) x).mpr ⟨c,h⟩)).elim
    · exact base
  intro x hx
  have fr := (Q.triangle_skin diag x).mpr ⟨(f,b),left hx⟩
  exact ⟨left hx,(t.cone_frontier j (g,c) (p.inside g hg) ej).subset ⟨ej.symm.subset hx.2,fr⟩⟩

theorem inter (hf : f ∈ A) (hg : g ∈ A) (ne : f ≠ g) :
    peak (z f) (Q.quad f).body ∩ peak (z g) (Q.quad g).body =
      (Q.quad f).body ∩ (Q.quad g).body := by
  refine Set.Subset.antisymm ?_ (inter_subset_inter (peak_base _ _) (peak_base _ _))
  rintro x ⟨hx,hy⟩
  obtain ⟨b,hb⟩ := (peak_quad Q diag f (z f) x).mp hx
  obtain ⟨c,hc⟩ := (peak_quad Q diag g (z g) x).mp hy
  obtain ⟨a,d⟩ := (p.half_inter hf hg ne b c).subset ⟨hb,hc⟩
  exact ⟨halfQuad_subset _ _ _ a,halfQuad_subset _ _ _ d⟩

end Peaks

#print axioms peak_base
#print axioms peak_quad
#print axioms Peaks.subset
#print axioms Peaks.frontier_eq
#print axioms Peaks.apex_out
#print axioms Peaks.half_inter
#print axioms Peaks.inter

end PolyHex.Prescribed
