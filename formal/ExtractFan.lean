import SurfaceUnion
import PlanarFan
import StarVisibility
import LinkTriangle
import FanContacts
import CleanGrid

/-!
# Extract one planar fan from each prescribed triangle through v
-/
namespace PolyHex.Prescribed.Refined
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable (t : Refined Q diag T) {v : X} {j : Fin F × Bool}

abbrev Link (v : X) := {p : Fin T × Fin 4 // t.vertices p.1 p.2 = v}

def piece (j : Fin F × Bool) (p : t.Link v) : Set X :=
  opposite (t.vertices p.val.1) p.val.2 ∩ Q.triangle diag j

theorem piece_hull (j) (p : t.Link v) :
    t.piece j p = convexHull ℝ ((t.rim v ∩ Q.triangle diag j) ∩ t.piece j p) := by
  obtain ⟨⟨i,a⟩,e⟩ := p
  change t.vertices i a = v at e
  subst v
  unfold piece
  change opposite (t.vertices i) a ∩ Q.triangle diag j = _
  have cv := (t.link_facet i a).1.2.2.1.inter (halfQuad_convex (Q.quad j.1) (diag j.1) j.2)
  have ex := t.link_trace i a j
  rw [← t.link_hull i a] at ex cv
  have gen := PyramidFaces.generated_by_vertices cv ex
  refine Subset.antisymm ?_ (convexHull_min inter_subset_right (by
    rw [← t.link_hull i a]; exact cv))
  rw [t.link_hull i a] at gen
  refine gen.subset.trans (convexHull_mono ?_)
  rintro _ ⟨⟨b,rfl⟩,h,hq⟩
  have hit := h
  exact ⟨⟨⟨t.link_subset_star i a hit,t.link_old i a b⟩,hq⟩,hit,hq⟩

theorem piece_contact (j) (p r : t.Link v) :
    IsExtreme ℝ (t.piece j p) (t.piece j p ∩ t.piece j r) := by
  have h := face_trace (t.link_meet p.val.1 p.val.2 r.val.1 r.val.2)
    (C:=t.piece j p) inter_subset_left
  have eq : t.piece j p ∩ t.piece j r =
      t.piece j p ∩ opposite (t.vertices r.val.1) r.val.2 :=
    Subset.antisymm (fun _ x => ⟨x.1,x.2.1⟩) (fun _ x => ⟨x.1,x.2,x.1.2⟩)
  rw [eq]
  exact h

theorem piece_cone (hj : v ∈ Q.triangle diag j) (p : t.Link v) :
    convexHull ℝ (insert v (t.piece j p)) =
      Tet (t.vertices p.val.1) ∩ Q.triangle diag j := by
  have eq := t.fan_piece p.val.1 p.val.2 j (p.property.symm ▸ hj)
  rw [p.property] at eq
  exact eq.symm

theorem piece_radial (hj : v ∈ Q.triangle diag j) (p r : t.Link v) :
    IsExtreme ℝ (convexHull ℝ (insert v (t.piece j p)))
      (convexHull ℝ (insert v (t.piece j p)) ∩ convexHull ℝ (insert v (t.piece j r))) := by
  rw [t.piece_cone hj p,t.piece_cone hj r]
  have h := face_trace (t.contact p.val.1 r.val.1)
    (C:=Tet (t.vertices p.val.1) ∩ Q.triangle diag j) inter_subset_left
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz line
  obtain ⟨a,b⟩ := h.2 hx hy ⟨hz.1,hz.2.1⟩ line
  exact ⟨⟨hx,a.2,hx.2⟩,hy,b.2,hy.2⟩

theorem piece_last (j) (p : t.Link v) (x) (hx : x ∈ t.piece j p)
    (y) (hy : y ∈ t.star v ∩ Q.triangle diag j) : x ∉ openSegment ℝ v y := by
  have e := p.property
  have h := t.opposite_last p.val.1 p.val.2 hx.1 (y:=y)
  rw [e] at h
  exact h hy.1

theorem fan_near (v : X) (j) :
    ∃ U : Set X, IsOpen U ∧ v ∈ U ∧ U ∩ Q.triangle diag j ⊆ t.star v ∩ Q.triangle diag j := by
  obtain ⟨U,o,m,h⟩ := t.incident_near v
  refine ⟨U,o,m,?_⟩
  rintro x ⟨hx,hj⟩
  have k := t.closed.frontier_subset ((Q.triangle_skin diag x).mpr ⟨j,hj⟩)
  obtain ⟨i,hi⟩ := (t.cover x).mp k
  exact ⟨⟨i,h x hx i hi,hi⟩,hj⟩

def planar_fan (hv : v ∈ t.Extra) (hj : v ∈ Q.triangle diag j) : PlanarFan (t.Link v) where
  frame := halfTriple (Q.quad j.1) (diag j.1) j.2
  independent := half_independent _ _ _
  v := v
  member := by rw [Tri,half_hull]; exact hj
  not_corner := by
    obtain ⟨_,_,_,_,h⟩ := hv
    rintro ⟨a,e⟩
    obtain ⟨b,be⟩ := half_corner (Q.quad j.1) (diag j.1) j.2 a
    exact h _ b (be.trans e)
  R := t.rim v ∩ Q.triangle diag j
  finite := (t.rim_finite v).inter_of_left _
  missing := fun h => h.1.2.2 rfl
  B := t.piece j
  S := t.star v ∩ Q.triangle diag j
  planar := by rw [Tri,half_hull]; exact inter_subset_right
  around := by rw [Tri,half_hull]; exact t.fan_near v j
  cover := by
    intro x
    rw [t.fan_cone hv j hj x]
    constructor
    · rintro ⟨i,a,e,h⟩
      exact ⟨⟨(i,a),e⟩,h⟩
    · rintro ⟨⟨⟨i,a⟩,e⟩,h⟩
      exact ⟨i,a,e,h⟩
  bases := t.piece_hull j
  last := t.piece_last j
  contact := t.piece_contact j
  radial := t.piece_radial hj

theorem planar_patch (solve : PlanarRemoval) (hv : v ∈ t.Extra)
    (hj : v ∈ Q.triangle diag j) : Nonempty (t.Patch v j) := by
  obtain ⟨s⟩ := solve (t.planar_fan hv hj)
  refine ⟨⟨s.count,s.vertices,s.independent,s.cover,fun i _ h => (s.old i h).1,s.contact,?_⟩⟩
  exact fun k a he hit => s.rim ⟨(k,a),he⟩ hit

#print axioms piece_hull
#print axioms piece_contact
#print axioms piece_cone
#print axioms piece_radial
#print axioms piece_last
#print axioms fan_near
#print axioms planar_fan
#print axioms planar_patch

end PolyHex.Prescribed.Refined
