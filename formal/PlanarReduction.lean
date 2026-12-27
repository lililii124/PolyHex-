import ExtractFan
import BoundaryApex
import SeamVertices

/-!
# Gluing separately triangulated planar sectors of a star

No compatibility choices are passed between two prescribed triangles.
On their common line through the deleted vertex, the remaining old
vertices form an affinely independent set. On the other side of the
patch each nonempty base trace is a face on both sides.
-/
namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable {v : X} {t : Refined Q diag T}

namespace Refined

abbrev Through (Q : Grid K F q) (diag : Fin F → Bool) (v : X) :=
  {j : Fin F × Bool // v ∈ Q.triangle diag j}

abbrev Patches (t : Refined Q diag T) (v : X) :=
  (j : Through Q diag v) → t.Patch v j.val

theorem link_patch {j : Fin F × Bool} (p : t.Patch v j) (i) (r : t.Link v) :
    IsExtreme ℝ (Tri (p.vertices i)) (Tri (p.vertices i) ∩ Tri (t.linkTri r.val.1 r.val.2)) ∧
    IsExtreme ℝ (Tri (t.linkTri r.val.1 r.val.2))
      (Tri (t.linkTri r.val.1 r.val.2) ∩ Tri (p.vertices i)) := by
  rw [t.link_hull]
  apply patch_exchange (T:=fun k => Tri (p.vertices k)) i p.contact
  rintro x ⟨hx,hb⟩
  have hit : x ∈ t.piece j r := ⟨hb,p.sub i hx⟩
  obtain ⟨k,hk⟩ := p.rim r.val.1 r.val.2 r.property ⟨x,hit⟩
  exact ⟨k,t.piece j r,hit,hk,t.link_trace _ _ _⟩

theorem patch_patch (hv : v ∈ t.Extra) (g : t.Patches v)
    (j k : Through Q diag v) (i l) :
    IsExtreme ℝ (Tri ((g j).vertices i))
      (Tri ((g j).vertices i) ∩ Tri ((g k).vertices l)) := by
  by_cases h : j = k
  · subst k
    exact (g j).contact i l
  · exact fan_meet (A:=Q.triangle diag j.val) (B:=Q.triangle diag k.val)
      (halfQuad_convex _ _ _) (halfQuad_convex _ _ _)
      (Q.triangle_contact diag _ _) (Q.triangle_contact diag _ _)
      ((g j).sub i) ((g k).sub l) ((g j).old i) ((g k).old l)
      (t.seam_independent hv j.property k.property (fun eq => h (Subtype.ext eq)))

theorem patches_indexed (hv : v ∈ t.Extra) (g : t.Patches v) :
    ∃ n, ∃ p : t.Retile v n, ∀ E, (∃ i, Tri (p.shell.vertices i) = E) ↔
      (∃ i a, t.vertices i a = v ∧ opposite (t.vertices i) a = E) ∨
      ∃ j k, Tri ((g j).vertices k) = E := by
  let J := Σ j : Through Q diag v, Fin (g j).count
  let w : (t.Link v ⊕ J) → Fin 3 → X :=
    Sum.elim (fun p => t.linkTri p.val.1 p.val.2) (fun p => (g p.1).vertices p.2)
  suffices H : ∃ n, ∃ p : t.Retile v n, ∀ E, (∃ i, Tri (p.shell.vertices i) = E) ↔
      ∃ i, Tri (w i) = E by
    obtain ⟨n,p,eq⟩ := H
    refine ⟨n,p,fun E => ?_⟩
    rw [eq]
    constructor
    · rintro ⟨(i|i),h⟩
      · exact Or.inl ⟨_,_,i.property,(t.link_hull _ _).symm.trans h⟩
      · exact Or.inr ⟨i.1,i.2,h⟩
    · rintro (⟨i,a,e,h⟩ | ⟨j,k,h⟩)
      · exact ⟨.inl ⟨(i,a),e⟩,(t.link_hull i a).trans h⟩
      · exact ⟨.inr ⟨j,k⟩,h⟩
  refine t.retile_indexed v w ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (i|i)
    · exact t.link_independent _ _
    · exact (g i.1).independent i.2
  · intro x
    rw [t.star_surface hv x]
    constructor
    · rintro (⟨i,a,e,h⟩|⟨hx,j,hj,h⟩)
      · exact ⟨.inl ⟨(i,a),e⟩,(t.link_hull i a).symm.subset h⟩
      · let k : Through Q diag v := ⟨j,hj⟩
        obtain ⟨i,hi⟩ := ((g k).cover x).mp ⟨hx,h⟩
        exact ⟨.inr ⟨k,i⟩,hi⟩
    · rintro ⟨(i|i),hi⟩
      · exact Or.inl ⟨_,_,i.property,(t.link_hull _ _).subset hi⟩
      · have hit := ((g i.1).cover x).mpr ⟨i.2,hi⟩
        exact Or.inr ⟨hit.1,i.1.val,i.1.property,hit.2⟩
  · rintro (i|i) (j|j)
    · change IsExtreme ℝ (Tri (t.linkTri i.val.1 i.val.2))
        (Tri (t.linkTri i.val.1 i.val.2) ∩ Tri (t.linkTri j.val.1 j.val.2))
      rw [t.link_hull,t.link_hull]
      exact t.link_meet _ _ _ _
    · exact (link_patch (g j.1) j.2 i).2
    · exact (link_patch (g i.1) i.2 j).1
    · exact patch_patch hv g i.1 j.1 i.2 j.2
  · exact fun i a e => ⟨.inl ⟨(i,a),e⟩,t.link_hull i a⟩
  · rintro (i|i) j
    · change IsExtreme ℝ (Tri (t.linkTri i.val.1 i.val.2))
        (Tri (t.linkTri i.val.1 i.val.2) ∩ Q.triangle diag j)
      rw [t.link_hull]
      exact t.link_trace _ _ _
    · exact face_trace (Q.triangle_contact diag _ _) ((g i.1).sub i.2)
  · rintro (i|i) a
    · obtain ⟨h,ne⟩ := t.link_old i.val.1 i.val.2 a
      exact ⟨h,fun eq => ne (eq.trans i.property.symm)⟩
    · exact ((g i.1).old i.2 (mem_range_self a)).2

theorem patches_retile (hv : v ∈ t.Extra) (g : t.Patches v) :
    ∃ n, Nonempty (t.Retile v n) := by
  obtain ⟨n,p,_⟩ := patches_indexed hv g
  exact ⟨n,⟨p⟩⟩

theorem from_plane (t : Refined Q diag T) (solve : PlanarRemoval) (hv : v ∈ t.Extra) :
    ∃ n, Nonempty (t.Retile v n) :=
  patches_retile hv (fun j => Classical.choice (t.planar_patch solve hv j.property))

theorem remove_extra (t : Refined Q diag T) (d : Domain K) (solve : PlanarRemoval)
    (hv : v ∈ t.Extra) : t.Drops v := by
  obtain ⟨_,⟨p⟩⟩ := t.from_plane solve hv
  exact t.drop_of_surface d hv p

end Refined

theorem surface_of_planar (solve : PlanarRemoval) : SurfaceStep := by
  intro K F q T Q diag _ _ t ne
  obtain ⟨v,hv⟩ := ne
  exact ⟨v,hv,t.from_plane solve hv⟩

theorem triangulation_of_planar (solve : PlanarRemoval) (d : Domain K) (Q : Grid K F q)
    (diag : Fin F → Bool) :
    ∃ T, ∃ r : Compatible Q diag T, Q.Rational → r.Rational :=
  prescribed_start (surface_of_planar solve) d Q diag

theorem via_planar {a b k : ℕ} (solve : PlanarRemoval) (build : LocalConstruction a b k) :
    TheoremOne :=
  via_surface (surface_of_planar solve) build

#print axioms Refined.link_patch
#print axioms Refined.patch_patch
#print axioms Refined.patches_indexed
#print axioms Refined.patches_retile
#print axioms Refined.from_plane
#print axioms Refined.remove_extra
#print axioms surface_of_planar
#print axioms triangulation_of_planar
#print axioms via_planar

end PolyHex.Prescribed
