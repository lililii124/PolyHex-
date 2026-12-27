import MirrorBandSites
import BeltInterface

/-!
# The four edges constituting the rim

Each exposed patch meets the mirror only in the convex hull of its
vertices on the mirror. These vertices belong to some rim edge. In the
opposite direction each edge lies on one specified triangle.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed Reflection
noncomputable section

def edge (i : Fin 4) := segment ℝ (base (odd i)) (base (even i))

theorem flat_in_segment {z x y : Plane} :
    flat (z,0) ∈ segment ℝ (flat (x,0)) (flat (y,0)) ↔ z ∈ segment ℝ x y := by
  rw [← flat_liftRim_segment,flat.injective.mem_set_image]
  exact ⟨fun h => h.1,fun h => ⟨h,rfl⟩⟩

theorem flat_in_open {z x y : Plane} (h : z ∈ openSegment ℝ x y) :
    flat (z,0) ∈ openSegment ℝ (flat (x,0)) (flat (y,0)) := by
  obtain ⟨a,b,ha,hb,u,rfl⟩ := h
  refine ⟨a,b,ha,hb,u,?_⟩
  rw [← map_smul,← map_smul,← map_add]
  exact congrArg flat (Prod.ext rfl (by simp))

private theorem on_edge : ∀ r, ∃ i, ∀ p ∈ nodes r, p.1 = false →
    p.2 = odd i ∨ p.2 = even i := by decide

private theorem adjacent : ∀ i, Adj (index (false,odd i)) (index (false,even i)) := by decide

namespace Model
variable (D : Model)

theorem middle_extreme (i : Fin 4) :
    IsExtreme ℝ D.halfBand.cell.body (segment ℝ (mid (odd i)) (mid (even i))) := by
  have a (j : Fin 4) : mid j = D.vertex false (index (false,j)) := D.point_index (false,j)
  rw [a,a]
  exact (((D.planes false).edge_iff _ _).mp (adjacent i)).2

private theorem clip_bottom (r : Cell) :
    IsExtreme ℝ (D.patch r) (D.patch r ∩ (D.halfBand.face 4).body) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz seg
  obtain ⟨a,b⟩ := (D.halfBand.facet 4).1.2.2.2.2 (D.patch_sub _ hx) (D.patch_sub _ hy) hz.2 seg
  exact ⟨⟨hx,a⟩,hy,b⟩

private theorem bottom_vertex (p : Site) (h : D.point p ∈ (D.halfBand.face 4).body) :
    p.1 = false := by
  rw [D.point_index] at h
  have u := ((D.planes false).side_iff 4 _).mp h
  exact (by decide : ∀ p, HexSupport.On 4 (index p) → p.1 = false) p u

theorem patch_rim (r : Cell) :
    ∃ i, D.patch r ∩ (D.halfBand.face 4).body ⊆ segment ℝ (mid (odd i)) (mid (even i)) := by
  obtain ⟨i,hi⟩ := on_edge r
  have cv := (D.patch_convex r).inter (D.halfBand.face 4).convex
  have ex := D.clip_bottom r
  rw [D.patch_hull] at cv ex ⊢
  rw [PyramidFaces.generated_by_vertices cv ex]
  refine ⟨i,convexHull_min ?_ (convex_segment _ _)⟩
  rintro _ ⟨⟨p,hp,rfl⟩,_,h⟩
  have b := D.bottom_vertex _ h
  rw [point,if_neg (by rw [b]; decide)]
  rcases hi p hp b with e|e
  · rw [e]
    exact left_mem_segment _ _ _
  · rw [e]
    exact right_mem_segment _ _ _

theorem edge_sub (i) : edge i ⊆ rim D.supports := by
  intro x hx
  have hit : flat (x,0) ∈ D.triangle (i,true) := by
    rw [D.triangle_true]
    exact segment_subset_convexHull (by simp : mid (odd i) ∈
      ({D.hi (even i),mid (odd i),mid (even i)} : Set X)) (by simp [mid]) (flat_in_segment.mpr hx)
  have up := (D.surface_triangles.symm.subset (Or.inr (mem_iUnion.mpr ⟨(i,true),hit⟩)))
  exact flat.injective.mem_set_image.mp up

theorem rim_edges : (⋃ i, edge i) = rim D.supports := by
  refine Subset.antisymm (iUnion_subset D.edge_sub) ?_
  intro x hx
  have h : (x,0) ∈ surface D.supports := hx
  obtain ⟨r,hr⟩ := mem_iUnion.mp (D.patch_cover.symm.subset (mem_image_of_mem flat h))
  obtain ⟨i,hi⟩ := D.patch_rim r
  have bot : flat (x,0) ∈ (D.halfBand.face 4).body := by
    rw [halfBand,HexSupport.Planes.certified_face,(D.planes false).side_eq]
    exact ⟨D.patch_sub r hr,rfl⟩
  exact mem_iUnion.mpr ⟨i,flat_in_segment.mp (hi ⟨hr,bot⟩)⟩

include D in
theorem middle_endpoint (i j : Fin 4) (h : mid i ∈ segment ℝ (mid (odd j)) (mid (even j))) :
    i = odd j ∨ i = even j := by
  have e := (mem_extremePoints_iff_forall_segment.mp (D.point_extreme (false,i))).2
    _ (D.point_extreme (false,odd j)).1 _ (D.point_extreme (false,even j)).1 h
  exact e.imp (fun u => (congrArg Prod.snd (D.point_inj u)).symm)
    (fun u => (congrArg Prod.snd (D.point_inj u)).symm)

include D in
theorem edge_private {i j : Fin 4} {z : Plane}
    (inside : z ∈ openSegment ℝ (base (odd i)) (base (even i))) (hit : z ∈ edge j) :
    i = j := by
  obtain ⟨h,k⟩ := (D.middle_extreme j).2 (D.point_extreme (false,odd i)).1
    (D.point_extreme (false,even i)).1 (flat_in_segment.mpr hit) (flat_in_open inside)
  exact (by decide : ∀ i j, (odd i = odd j ∨ odd i = even j) →
    (even i = odd j ∨ even i = even j) → i = j) i j
    (D.middle_endpoint _ _ h) (D.middle_endpoint _ _ k)

#print axioms middle_extreme
#print axioms patch_rim
#print axioms edge_sub
#print axioms rim_edges
#print axioms middle_endpoint
#print axioms edge_private
end Model
#print axioms flat_in_segment
#print axioms flat_in_open
end
end PolyHex.MirrorBand
