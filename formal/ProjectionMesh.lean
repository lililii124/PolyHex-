import Projection
import Cubical
import Mathlib.Analysis.Convex.Topology

/-!
  Projective transport of an actual cubical mesh. The new cell at each index
  has the projected body and the same corner indexing. Each field of HexCell
  and Mesh is reconstructed in the target chart, including closedness,
  the two directions of the edge test, the face walk and exact coverage.
-/

namespace PolyHex.Projection

noncomputable section
open Set
open Cubical (HexCell Mesh Corner)

variable {M N : Hom} {K : Set X} {ι : Type}

/-- The actual corner set is finite, so the cell body is compact. -/
theorem cell_compact (c : HexCell) : IsCompact c.body := by
  rw [c.hull]
  exact (finite_range c.corner).isCompact_convexHull

theorem cell_positive (c : HexCell) (hv : ∀ u, 0 < D M (c.corner u)) :
    PositiveOn M c.body := by
  rw [c.hull]
  apply positive_convexHull
  rintro _ ⟨u,rfl⟩
  exact hv u

/-- Projection preserves the face-walk condition by pulling a target face
    back to its unique source face. -/
private theorem project_walk (c : HexCell) (hp : PositiveOn M c.body)
    (hi : InjOn (F M) c.body) (T : Set X) (ht : Convex ℝ T)
    (he : IsExtreme ℝ (F M '' c.body) T) (u v : Corner)
    (hu : F M (c.corner u) ∈ T) (hv : F M (c.corner v) ∈ T) :
    F M (c.corner (Cubical.first u v)) ∈ T ∧
      F M (c.corner (Cubical.second u v)) ∈ T := by
  obtain ⟨S,⟨hs,hs',himg⟩,_⟩ := face_preimage hp hi c.convex ht he
  rw [← himg] at hu hv ⊢
  obtain ⟨h₁,h₂⟩ := c.face_walk S hs hs' u v
    ((hi.mem_image_iff hs'.1 (c.inside u)).mp hu)
    ((hi.mem_image_iff hs'.1 (c.inside v)).mp hv)
  exact ⟨mem_image_of_mem _ h₁, mem_image_of_mem _ h₂⟩

theorem projected_hull (c : HexCell) (hp : PositiveOn M c.body) :
    F M '' c.body = convexHull ℝ (range (F M ∘ c.corner)) := by
  have hv : PositiveOn M (range c.corner) := by
    rintro _ ⟨u,rfl⟩
    exact hp (c.inside u)
  rw [c.hull, image_convexHull hv, range_comp]

def mapCell (c : HexCell) (hm : Function.Injective M) (hp : PositiveOn M c.body) :
    HexCell where
  corner := F M ∘ c.corner
  injective := fun u v h => c.injective (injOn_of_homogeneous hm hp (c.inside u) (c.inside v) h)
  body := F M '' c.body
  hull := projected_hull c hp
  closed := by
    rw [projected_hull c hp]
    exact (finite_range (F M ∘ c.corner)).isClosed_convexHull
  extreme := by
    intro u
    rw [← image_extremePoints hp (injOn_of_homogeneous hm hp) c.convex]
    exact mem_image_of_mem _ (c.extreme u)
  edges := by
    intro u v
    simp only [Function.comp_apply]
    rw [← image_segment (hp (c.inside u)) (hp (c.inside v)),
      image_isExtreme_iff hp (injOn_of_homogeneous hm hp) c.convex
        (c.convex.segment_subset (c.inside u) (c.inside v))]
    exact c.edges u v
  face_walk := project_walk c hp (injOn_of_homogeneous hm hp)

theorem mapCell_body (c : HexCell) (hm : Function.Injective M) (hp : PositiveOn M c.body) :
    (mapCell c hm hp).body = F M '' c.body := rfl

theorem mapCell_corner (c : HexCell) (hm : Function.Injective M) (hp : PositiveOn M c.body)
    (u : Corner) : (mapCell c hm hp).corner u = F M (c.corner u) := rfl

theorem mapCell_color (c : HexCell) (hm : Function.Injective M) (hp : PositiveOn M c.body)
    (u : Corner) : (mapCell c hm hp).color (F M (c.corner u)) = c.color (c.corner u) :=
  ((mapCell c hm hp).color_at u).trans (c.color_at u).symm

/-- Positivity can be verified by finitely many tests for any finite mesh. -/
theorem mesh_positive (m : Mesh K ι) (hv : ∀ i u, 0 < D M ((m.cell i).corner u)) :
    PositiveOn M K := by
  intro x hx
  obtain ⟨i,hi⟩ := (m.cover x).mp hx
  exact cell_positive (m.cell i) (hv i) hi

def mapMesh (m : Mesh K ι) (hm : Function.Injective M) (hp : PositiveOn M K) :
    Mesh (F M '' K) ι where
  cell := fun i => mapCell (m.cell i) hm (fun _ hx => hp (m.subset i hx))
  cover := by
    intro y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi⟩ := (m.cover x).mp hx
      exact ⟨i,x,hi,rfl⟩
    · rintro ⟨i,x,hx,rfl⟩
      exact ⟨x,m.subset i hx,rfl⟩
  meet := by
    intro i j
    have hi := injOn_of_homogeneous hm hp
    have hp' : PositiveOn M (m.cell i).body := fun _ hx => hp (m.subset i hx)
    rw [mapCell_body, mapCell_body, ← image_inter hi (m.subset i) (m.subset j)]
    exact (image_isExtreme_iff hp' (hi.mono (m.subset i)) (m.cell i).convex
      inter_subset_left).mpr (m.meet i j)

theorem exact_cover (m : Mesh K ι) (hm : Function.Injective M) (hp : PositiveOn M K) :
    (⋃ i, ((mapMesh m hm hp).cell i).body) = F M '' K := by
  ext y
  rw [mem_iUnion, (mapMesh m hm hp).cover]

theorem exact_meet (m : Mesh K ι) (hm : Function.Injective M) (hp : PositiveOn M K) (i j : ι) :
    ((mapMesh m hm hp).cell i).body ∩ ((mapMesh m hm hp).cell j).body =
      F M '' ((m.cell i).body ∩ (m.cell j).body) :=
  (image_inter (injOn_of_homogeneous hm hp) (m.subset i) (m.subset j)).symm

theorem member_iff (m : Mesh K ι) (hm : Function.Injective M) (hp : PositiveOn M K)
    (i : ι) {x : X} (hx : x ∈ K) :
    F M x ∈ ((mapMesh m hm hp).cell i).body ↔ x ∈ (m.cell i).body :=
  (injOn_of_homogeneous hm hp).mem_image_iff (m.subset i) hx

theorem contact_iff (m : Mesh K ι) (hm : Function.Injective M) (hp : PositiveOn M K) (i j : ι) :
    (((mapMesh m hm hp).cell i).body ∩ ((mapMesh m hm hp).cell j).body).Nonempty ↔
      ((m.cell i).body ∩ (m.cell j).body).Nonempty := by
  rw [exact_meet, image_nonempty]

/-- Construct the projected mesh from corner checks alone. -/
def mapMeshOfCorners (m : Mesh K ι) (hm : Function.Injective M)
    (hv : ∀ i u, 0 < D M ((m.cell i).corner u)) : Mesh (F M '' K) ι :=
  mapMesh m hm (mesh_positive m hv)

theorem inverse_image (hinv : Function.LeftInverse N M) (hp : PositiveOn M K) :
    F N '' (F M '' K) = K := by
  apply Subset.antisymm
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    rwa [(inverse_chart hinv (hp hx)).2]
  · intro x hx
    exact ⟨F M x, ⟨x,hx,rfl⟩, (inverse_chart hinv (hp hx)).2⟩

private theorem cell_ext {c d : HexCell} (h : c.corner = d.corner) (k : c.body = d.body) :
    c = d := by
  cases c
  cases d
  cases h
  cases k
  rfl

/-- The inverse chart recovers each cell with its original numbering. -/
theorem roundtrip (m : Mesh K ι) (hinv : Function.LeftInverse N M)
    (hback : Function.LeftInverse M N) (hp : PositiveOn M K) (i : ι) :
    (mapMesh (mapMesh m hinv.injective hp) hback.injective (inverse_positive hinv hp)).cell i =
      m.cell i := by
  apply cell_ext
  · funext u
    exact (inverse_chart hinv (hp (m.subset i ((m.cell i).inside u)))).2
  · exact inverse_image hinv (show PositiveOn M (m.cell i).body from
      fun _ hx => hp (m.subset i hx))

/-- Invertible positive changes of chart preserve existence with a fixed cell index set. -/
theorem mesh_iff (hinv : Function.LeftInverse N M) (hback : Function.LeftInverse M N)
    (hp : PositiveOn M K) : Nonempty (Mesh (F M '' K) ι) ↔ Nonempty (Mesh K ι) := by
  constructor
  · rintro ⟨m⟩
    have m' := mapMesh m hback.injective (inverse_positive hinv hp)
    rw [inverse_image hinv hp] at m'
    exact ⟨m'⟩
  · rintro ⟨m⟩
    exact ⟨mapMesh m hinv.injective hp⟩

#print axioms cell_compact
#print axioms cell_positive
#print axioms projected_hull
#print axioms mapCell
#print axioms mapCell_body
#print axioms mapCell_corner
#print axioms mapCell_color
#print axioms mesh_positive
#print axioms mapMesh
#print axioms exact_cover
#print axioms exact_meet
#print axioms member_iff
#print axioms contact_iff
#print axioms mapMeshOfCorners
#print axioms inverse_image
#print axioms roundtrip
#print axioms mesh_iff

end
end PolyHex.Projection
