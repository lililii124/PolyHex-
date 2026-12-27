import HalfTemplateQuad

/-!
# Coverage and intersections of the five reference faces

The linear embedding carries the planar half-plane certificates to
the ambient space. Relative interiors are witnessed in the plane.
-/

namespace PolyHex.HalfTemplate
open Cubical Set
open Template (P)
noncomputable section

def triangle : Set X := convexHull ℝ {s, i, m}

theorem triangle_image : triangle = embed '' Template.triangle := by
  rw [Template.triangle_hull, LinearMap.image_convexHull]
  simp only [image_insert_eq, image_singleton]
  rfl

theorem coverage (x : X) : x ∈ triangle ↔ ∃ k, x ∈ (quad k).body := by
  rw [triangle_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨t, ht⟩ := (Template.coverage p).mp hp
    obtain ⟨k, rfl⟩ := tile_bijective.surjective t
    exact ⟨k, (quad_body k).symm ▸ mem_image_of_mem embed ht⟩
  · rintro ⟨k, hk⟩
    rw [quad_body] at hk
    obtain ⟨p, hp, rfl⟩ := hk
    exact mem_image_of_mem _ ((Template.coverage p).mpr ⟨tile k, hp⟩)

theorem cover : (⋃ k, (quad k).body) = triangle := by
  ext x
  rw [mem_iUnion, coverage]

theorem subset (k : Fin 5) : (quad k).body ⊆ triangle :=
  fun x hx => (coverage x).mpr ⟨k, hx⟩

private theorem image_extreme {S T : Set P} (h : IsExtreme ℝ S T) :
    IsExtreme ℝ (embed '' S) (embed '' T) := by
  refine ⟨image_mono h.1, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ ⟨a, b, ha, hb, sum, eq⟩
  have line : z ∈ openSegment ℝ x y :=
    ⟨a, b, ha, hb, sum, embed_injective (by rw [map_add, map_smul, map_smul, eq])⟩
  obtain ⟨u, w⟩ := h.2 hx hy hz line
  exact ⟨mem_image_of_mem _ u, mem_image_of_mem _ w⟩

theorem meet (k l : Fin 5) :
    IsExtreme ℝ (quad k).body ((quad k).body ∩ (quad l).body) := by
  rw [quad_body, quad_body, ← image_inter embed_injective]
  exact image_extreme (Template.contact _ _)

theorem common (k l : Fin 5) :
    IsExtreme ℝ (quad k).body ((quad k).body ∩ (quad l).body) ∧
      IsExtreme ℝ (quad l).body ((quad k).body ∩ (quad l).body) :=
  ⟨meet k l, by rw [inter_comm]; exact meet l k⟩

private theorem plane_interior {a b c : ℝ} {p : P} (h : a*p.1 + b*p.2 < c) :
    p ∈ interior (Template.halfPlane a b c) := by
  refine mem_interior.mpr ⟨{x : P | a*x.1 + b*x.2 < c}, ?_, ?_, h⟩
  · intro x hx
    exact (show a*x.1 + b*x.2 < c from hx).le
  · exact isOpen_lt ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const

theorem planar_interior (t : Template.Tile) : (interior (Template.cell t)).Nonempty := by
  let p : Template.Tile → P
    | .core => (3, 3)
    | .bottom => (4, 1)
    | .slant => (5, 4)
    | .upper => (1, 6)
    | .lower => (1/2, 3)
  refine ⟨p t, ?_⟩
  cases t
  all_goals
    simp only [Template.cell, interior_inter, mem_inter_iff]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> apply plane_interior <;> norm_num [p]

theorem distinct : Function.Injective (fun k => (quad k).body) := by
  intro k l h
  change (quad k).body = (quad l).body at h
  rw [quad_body, quad_body] at h
  have same := image_injective.mpr embed_injective h
  apply tile_bijective.injective
  by_contra ne
  obtain ⟨p, hp⟩ := planar_interior (tile k)
  exact disjoint_left.mp (Template.no_overlap ne) hp (same ▸ interior_subset hp)

def edge (k : Fin 5) (j : Fin 4) := segment ℝ ((quad k).v j) ((quad k).v (j+1))

theorem edge_extreme (k : Fin 5) (j : Fin 4) : IsExtreme ℝ (quad k).body (edge k j) :=
  (quad k).sides j

private theorem on_segment {k l : Fin 5} {a b : P}
    (h : Template.cell (tile k) ∩ Template.cell (tile l) = segment ℝ a b) :
    (quad k).body ∩ (quad l).body = segment ℝ (embed a) (embed b) := by
  rw [quad_body, quad_body, ← image_inter embed_injective, h,
    ← convexHull_pair, LinearMap.image_convexHull, image_insert_eq, image_singleton,
    convexHull_pair]

theorem shared_edges :
    (quad 0).body ∩ (quad 1).body = edge 0 0 ∧
    (quad 0).body ∩ (quad 2).body = edge 0 1 ∧
    (quad 0).body ∩ (quad 3).body = edge 0 2 ∧
    (quad 0).body ∩ (quad 4).body = edge 0 3 ∧
    (quad 1).body ∩ (quad 2).body = edge 1 1 ∧
    (quad 1).body ∩ (quad 4).body = edge 1 3 ∧
    (quad 2).body ∩ (quad 3).body = edge 2 1 ∧
    (quad 3).body ∩ (quad 4).body = edge 3 1 := by
  obtain ⟨a, b, c, e, f, g, h, r⟩ := Template.shared_edges
  refine ⟨on_segment a, on_segment b, on_segment c, on_segment e, on_segment f, ?_,
    on_segment h, on_segment r⟩
  exact (on_segment (k := 1) (l := 4) g).trans (segment_symm ℝ _ _)

theorem opposite_pairs :
    Disjoint (quad 1).body (quad 3).body ∧ Disjoint (quad 2).body (quad 4).body := by
  simp only [quad_body, Set.disjoint_image_iff embed_injective]
  exact Template.opposite_pairs

#print axioms triangle_image
#print axioms coverage
#print axioms cover
#print axioms meet
#print axioms common
#print axioms planar_interior
#print axioms distinct
#print axioms edge_extreme
#print axioms shared_edges
#print axioms opposite_pairs

end
end PolyHex.HalfTemplate
