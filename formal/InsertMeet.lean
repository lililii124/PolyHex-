import TetInsertion
import PatchContact
import FanContacts

/-!
# Conforming insertion into all incident tetrahedra

Each incident parent contributes the cones from v to the opposite
facets that do not contain v. A nonincident parent is unchanged.
-/
namespace PolyHex.Prescribed
open Cubical Set

def children (w : Fin 4 → X) (v : X) : Set (Fin 4 → X) :=
  {u | (v ∉ Tet w ∧ u = w) ∨
    (v ∈ Tet w ∧ ∃ a, v ∉ opposite w a ∧ u = insertTet w v a)}

variable {w r u p : Fin 4 → X} {v : X}

theorem child_sub (h : u ∈ children w v) : Tet u ⊆ Tet w := by
  rcases h with ⟨_,rfl⟩|⟨hv,a,_,rfl⟩
  · exact Subset.rfl
  rw [insertTet_hull]
  exact convexHull_min (insert_subset hv (convexHull_mono (image_subset_range w _)))
    (convex_convexHull ℝ _)

theorem child_independent (hw : AffineIndependent ℝ w)
    (h : u ∈ children w v) : AffineIndependent ℝ u := by
  rcases h with ⟨_,rfl⟩|⟨hv,a,ha,rfl⟩
  · exact hw
  · exact insertTet_independent hw hv a ha

theorem child_cover (hw : AffineIndependent ℝ w) (v x : X) :
    x ∈ Tet w ↔ ∃ u ∈ children w v, x ∈ Tet u := by
  constructor
  · intro hx
    by_cases hv : v ∈ Tet w
    · obtain ⟨a,ha,hit⟩ := (insertTet_cover hw hv x).mp hx
      exact ⟨_,Or.inr ⟨hv,a,ha,rfl⟩,hit⟩
    · exact ⟨w,Or.inl ⟨hv,rfl⟩,hx⟩
  · rintro ⟨u,hu,hit⟩
    exact child_sub hu hit

#print axioms child_sub
#print axioms child_independent
#print axioms child_cover

namespace Insertion
open Cone (cone ray)
variable {A B F G : Set X} {d : X} {s t : ℝ}

/-- A hit of a facet missing the apex bounds the parameters in any
    other incident parent that meets the first one in a face. -/
theorem last (cv : Convex ℝ B) (ba : IsExtreme ℝ B (B ∩ A))
    (ef : IsExtreme ℝ A F) (a : v ∈ A) (b : v ∈ B) (out : v ∉ F)
    (pos : 0 < s) (fs : ray v d s ∈ F) (bt : ray v d t ∈ B) : t ≤ s := by
  apply le_of_not_gt
  intro lt
  have pt := pos.trans lt
  have seg : ray v d s ∈ openSegment ℝ v (ray v d t) := by
    rw [openSegment_eq_image']
    exact ⟨s/t,⟨div_pos pos pt,(div_lt_one pt).mpr lt⟩,
      by simp only [ray,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ pt.ne']⟩
  have at' := (ba.2 b bt ⟨cv.openSegment_subset b bt seg,ef.1 fs⟩ seg).2.2
  exact out (ef.2 a at' fs seg).1

theorem shared (ca : Convex ℝ A) (cb : Convex ℝ B)
    (ab : IsExtreme ℝ A (A ∩ B)) (ba : IsExtreme ℝ B (B ∩ A))
    (ef : IsExtreme ℝ A F) (eg : IsExtreme ℝ B G)
    (a : v ∈ A) (b : v ∈ B) (vf : v ∉ F) (vg : v ∉ G) :
    cone v F ∩ cone v G = cone v (F ∩ G) := by
  refine Subset.antisymm ?_ (subset_inter (Cone.cone_mono inter_subset_left)
    (Cone.cone_mono inter_subset_right))
  rintro x ⟨xf,xg⟩
  by_cases eq : x = v
  · exact eq.symm ▸ Cone.apex v _
  obtain ⟨s,hs,fs⟩ := (Cone.mem_cone eq).mp xf
  obtain ⟨t,ht,gt⟩ := (Cone.mem_cone eq).mp xg
  have st := last ca ab eg b a vg (zero_lt_one.trans_le ht) gt (ef.1 fs)
  have ts := last cb ba ef a b vf (zero_lt_one.trans_le hs) fs (eg.1 gt)
  exact (Cone.mem_cone eq).mpr ⟨s,hs,fs,(le_antisymm st ts).symm ▸ gt⟩

theorem mixed (cb : Convex ℝ B) (ba : IsExtreme ℝ B (B ∩ A))
    (eg : IsExtreme ℝ B G) (b : v ∈ B) (miss : v ∉ A) :
    A ∩ cone v G = A ∩ G := by
  refine Subset.antisymm ?_ (fun x hx => ⟨hx.1, Or.inr
    (mem_iUnion₂.mpr ⟨x,hx.2,right_mem_segment ℝ _ _⟩)⟩)
  rintro x ⟨xa,xc⟩
  have ne : x ≠ v := fun e => miss (e ▸ xa)
  obtain ⟨y,yg,seg⟩ := mem_iUnion₂.mp ((mem_insert_iff.mp xc).resolve_left ne)
  rw [← insert_endpoints_openSegment] at seg
  rcases seg with e|e|line
  · exact (ne e).elim
  · exact ⟨xa,e.symm ▸ yg⟩
  · have hit := cb.openSegment_subset b (eg.1 yg) line
    exact (miss (ba.2 b (eg.1 yg) ⟨hit,xa⟩ line).1.2).elim

theorem cones (hw : AffineIndependent ℝ w) (hr : AffineIndependent ℝ r)
    (wr : IsExtreme ℝ (Tet w) (Tet w ∩ Tet r))
    (rw' : IsExtreme ℝ (Tet r) (Tet r ∩ Tet w))
    (vw : v ∈ Tet w) (vr : v ∈ Tet r)
    (a b : Fin 4) (va : v ∉ opposite w a) (vb : v ∉ opposite r b) :
    IsExtreme ℝ (Tet (insertTet w v a))
      (Tet (insertTet w v a) ∩ Tet (insertTet r v b)) := by
  have fa := (opposite_facet hw a).1
  have fb := (opposite_facet hr b).1
  have h := (patch_restrict fb.2.2.2 rw' wr).2
  rw [inter_comm] at h
  have ex := face_trace h fa.2.2.2.1
  have cv := fa.2.2.1.inter fb.2.2.1
  have eq := shared (convex_convexHull ℝ _) (convex_convexHull ℝ _)
    wr rw' fa.2.2.2 fb.2.2.2 vw vr va vb
  rw [Cone.cone_hull v fa.2.2.1,Cone.cone_hull v fb.2.2.1,Cone.cone_hull v cv] at eq
  rw [insertTet_hull,insertTet_hull,eq]
  have base : convexHull ℝ (range (w ∘ a.succAbove)) = opposite w a := by
    rw [range_comp,Fin.range_succAbove,compl_eq_univ_diff,opposite]
  have result := PyramidFaces.cone_extreme (z:=v) (t:=w ∘ a.succAbove)
    (insertTet_independent hw vw a va) cv (by rw [base]; exact ex)
  rw [base] at result
  exact result

#print axioms last
#print axioms shared
#print axioms mixed
#print axioms cones

end Insertion

theorem child_contact (hw : AffineIndependent ℝ w) (hr : AffineIndependent ℝ r)
    (wr : IsExtreme ℝ (Tet w) (Tet w ∩ Tet r))
    (rw' : IsExtreme ℝ (Tet r) (Tet r ∩ Tet w))
    (hu : u ∈ children w v) (hp : p ∈ children r v) :
    IsExtreme ℝ (Tet u) (Tet u ∩ Tet p) := by
  rcases hp with ⟨_,rfl⟩|⟨vr,b,vb,rfl⟩
  · exact face_trace wr (child_sub hu)
  rcases hu with ⟨vw,rfl⟩|⟨vw,a,va,rfl⟩
  · have fb := (opposite_facet hr b).1
    rw [insertTet_hull,← Cone.cone_hull v fb.2.2.1,
      Insertion.mixed (convex_convexHull ℝ _) rw' fb.2.2.2 vr vw,inter_comm]
    exact (patch_restrict fb.2.2.2 rw' wr).2
  · exact Insertion.cones hw hr wr rw' vw vr a b va vb

#print axioms child_contact

end PolyHex.Prescribed
