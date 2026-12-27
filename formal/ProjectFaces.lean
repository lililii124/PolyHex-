import ProjectionMesh
import Prescribed

/-!
# Facets and quadrilaterals in a positive projective chart

Maximality among proper faces is tested in the entire image body.
Pulling back each candidate face therefore also excludes new facets.
The four vertices of a quadrilateral keep their cyclic indices.
-/
namespace PolyHex.Projection
noncomputable section
open Set Prescribed

variable {M : Hom} {s t : Set X}

theorem image_properFace_iff (hp : PositiveOn M s) (hi : InjOn (F M) s)
    (hs : Convex ℝ s) (sub : t ⊆ s) :
    ProperFace (F M '' s) (F M '' t) ↔ ProperFace s t := by
  unfold ProperFace
  rw [image_nonempty, ne_eq, hi.image_eq_image_iff sub (Subset.refl s),
    image_convex_iff hp hi hs sub, image_isExtreme_iff hp hi hs sub]

theorem image_facet_iff (hp : PositiveOn M s) (hi : InjOn (F M) s)
    (hs : Convex ℝ s) (sub : t ⊆ s) :
    Facet (F M '' s) (F M '' t) ↔ Facet s t := by
  constructor
  · rintro ⟨ht,maximal⟩
    refine ⟨(image_properFace_iff hp hi hs sub).mp ht,?_⟩
    intro u hu inc
    have sub' := hu.2.2.2.1
    exact (hi.image_eq_image_iff sub sub').mp
      (maximal _ ((image_properFace_iff hp hi hs sub').mpr hu) (image_mono inc))
  · rintro ⟨ht,maximal⟩
    refine ⟨(image_properFace_iff hp hi hs sub).mpr ht,?_⟩
    intro v hv inc
    obtain ⟨u,⟨_,ex,rfl⟩,_⟩ := face_preimage hp hi hs hv.2.2.1 hv.2.2.2
    have hu := (image_properFace_iff hp hi hs ex.1).mp hv
    exact (hi.image_eq_image_iff sub ex.1).mpr
      (maximal u hu ((hi.image_subset_image_iff sub ex.1).mp inc))

theorem facet_preimage (hp : PositiveOn M s) (hi : InjOn (F M) s)
    (hs : Convex ℝ s) (ht : Facet (F M '' s) t) :
    ∃! u : Set X, Facet s u ∧ F M '' u = t := by
  obtain ⟨u,⟨_,ex,rfl⟩,_⟩ := face_preimage hp hi hs ht.1.2.2.1 ht.1.2.2.2
  refine ⟨u,⟨(image_facet_iff hp hi hs ex.1).mp ht,rfl⟩,?_⟩
  rintro v ⟨hv,eq⟩
  exact (hi.image_eq_image_iff hv.1.2.2.2.1 ex.1).mp eq

/-- The four denominator tests suffice on the whole quadrilateral. -/
theorem quad_positive (q : Quad) (hv : ∀ i, 0 < D M (q.v i)) : PositiveOn M q.body := by
  apply positive_convexHull
  rintro _ ⟨i,rfl⟩
  exact hv i

theorem projected_quad_hull (q : Quad) (hp : PositiveOn M q.body) :
    F M '' q.body = convexHull ℝ (range (F M ∘ q.v)) := by
  have hv : PositiveOn M (range q.v) := by
    rintro _ ⟨i,rfl⟩
    exact hp (q.corners i).1
  rw [Quad.body, image_convexHull hv, range_comp]

/-- The diagonal intersection, extreme corners, and four sides are transported
    without reordering the vertices. -/
def mapQuad (q : Quad) (hm : Function.Injective M) (hp : PositiveOn M q.body) : Quad where
  v := F M ∘ q.v
  inj := fun i j eq => q.inj (injOn_of_homogeneous hm hp
    (q.corners i).1 (q.corners j).1 eq)
  diagonals := by
    obtain ⟨x,hx,hy⟩ := q.diagonals
    refine ⟨F M x,?_,?_⟩
    · rw [Function.comp_apply,Function.comp_apply,
        ← image_openSegment (hp (q.corners 0).1) (hp (q.corners 2).1)]
      exact mem_image_of_mem _ hx
    · rw [Function.comp_apply,Function.comp_apply,
        ← image_openSegment (hp (q.corners 1).1) (hp (q.corners 3).1)]
      exact mem_image_of_mem _ hy
  corners := by
    intro i
    rw [← projected_quad_hull q hp,
      ← image_extremePoints hp (injOn_of_homogeneous hm hp) (convex_convexHull ℝ _)]
    exact mem_image_of_mem _ (q.corners i)
  sides := by
    intro i
    rw [← projected_quad_hull q hp, Function.comp_apply, Function.comp_apply,
      ← image_segment (hp (q.corners i).1) (hp (q.corners (i+1)).1)]
    exact (image_isExtreme_iff hp (injOn_of_homogeneous hm hp)
      (convex_convexHull ℝ _) (q.sides i).1).mpr (q.sides i)

theorem mapQuad_body (q : Quad) (hm : Function.Injective M) (hp : PositiveOn M q.body) :
    (mapQuad q hm hp).body = F M '' q.body :=
  (projected_quad_hull q hp).symm

theorem mapQuad_v (q : Quad) (hm : Function.Injective M) (hp : PositiveOn M q.body)
    (i : Fin 4) : (mapQuad q hm hp).v i = F M (q.v i) := rfl

#print axioms image_properFace_iff
#print axioms image_facet_iff
#print axioms facet_preimage
#print axioms quad_positive
#print axioms projected_quad_hull
#print axioms mapQuad
#print axioms mapQuad_body
#print axioms mapQuad_v

end
end PolyHex.Projection
