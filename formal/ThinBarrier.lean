import Thin
import LocalKernel
import Mathlib.Analysis.Normed.Affine.AddTorsorBases

/-!
# Polygonal paths avoiding finitely many lines

From any starting point off the exceptional set, forbid the affine
span of that point and each covering line. The remaining destinations
contain an open dense set, even when a covering line passes through
the starting point. Two starts can therefore share a destination
in any nonempty open set of viewpoints.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {E : Set X}

namespace Thin

private theorem plane_dense {S : Set X} (h : Coplanar ℝ S) :
    Dense (↑(affineSpan ℝ S) : Set X)ᶜ := by
  rw [dense_iff_closure_eq,closure_compl,← compl_empty,compl_inj_iff]
  apply not_nonempty_iff_eq_empty.mp
  intro inside
  have lifted := inside.mono (interior_mono (subset_convexHull ℝ _))
  have top := affineSpan_eq_top_of_nonempty_interior lifted
  rw [AffineSubspace.affineSpan_coe] at top
  have rank := h.finrank_le_two
  rw [← direction_affineSpan,top,AffineSubspace.direction_top] at rank
  simp [X] at rank

private def shadow (a : X) (L : Set (Set X)) : Set X :=
  ⋃ S ∈ L, (↑(affineSpan ℝ (insert a S)) : Set X)

private theorem shadow_closed (a : X) {L : Set (Set X)} (fin : L.Finite) :
    IsClosed (shadow a L) :=
  fin.isClosed_biUnion (fun _ _ => AffineSubspace.closed_of_finiteDimensional _)

private theorem shadow_dense (a : X) {L : Set (Set X)} (fin : L.Finite)
    (col : ∀ S ∈ L, Collinear ℝ S) : Dense (shadow a L)ᶜ := by
  classical
  refine fin.induction_on (C:=fun M =>
    (∀ S ∈ M, Collinear ℝ S) → Dense (shadow a M)ᶜ) ?_ ?_ col
  · simp [shadow]
  · intro S M _ _ ih h
    have prev := ih (fun P hp => h P (mem_insert_of_mem S hp))
    rw [shadow,biUnion_insert,compl_union]
    exact (plane_dense ((h S (mem_insert _ _)).coplanar_insert a)).inter_of_isOpen_left
      prev (AffineSubspace.closed_of_finiteDimensional _).isOpen_compl

theorem dense (h : Thin E) : Dense Eᶜ := by
  obtain ⟨L,fin,col,inc⟩ := h
  refine (shadow_dense 0 fin col).mono (compl_subset_compl.mpr ?_)
  intro x hx
  obtain ⟨S,hS,xs⟩ := mem_sUnion.mp (inc hx)
  exact mem_iUnion₂.mpr ⟨S,hS,subset_affineSpan ℝ _ (mem_insert_of_mem 0 xs)⟩

theorem open_avoid (h : Thin E) {a : X} (ha : a ∉ E) :
    ∃ G : Set X, IsOpen G ∧ Dense G ∧ ∀ z ∈ G, Disjoint (segment ℝ a z) E := by
  obtain ⟨L,fin,col,inc⟩ := h
  refine ⟨(shadow a L)ᶜ,(shadow_closed a fin).isOpen_compl,shadow_dense a fin col,?_⟩
  intro z hz
  apply disjoint_left.mpr
  intro y hy hit
  obtain ⟨S,hS,ys⟩ := mem_sUnion.mp (inc hit)
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t,_,rfl⟩ := hy
  have nz : t ≠ 0 := by
    rintro rfl
    rw [AffineMap.lineMap_apply_zero] at hit
    exact ha hit
  apply hz
  refine mem_iUnion₂.mpr ⟨S,hS,?_⟩
  have av : a ∈ affineSpan ℝ (insert a S) := subset_affineSpan ℝ _ (mem_insert _ _)
  have yv := subset_affineSpan ℝ _ (mem_insert_of_mem a ys)
  have step := AffineMap.lineMap_mem t⁻¹ av yv
  rwa [AffineMap.lineMap_lineMap_right,inv_mul_cancel₀ nz,AffineMap.lineMap_apply_one] at step

theorem avoid (h : Thin E) {a : X} (ha : a ∉ E) :
    Dense {z | Disjoint (segment ℝ a z) E} := by
  obtain ⟨_,_,d,free⟩ := h.open_avoid ha
  exact d.mono (fun _ hz => free _ hz)

theorem joint_avoid (h : Thin E) {a b : X} (ha : a ∉ E) (hb : b ∉ E)
    {W : Set X} (op : IsOpen W) (ne : W.Nonempty) :
    ∃ z ∈ W, Disjoint (segment ℝ a z) E ∧ Disjoint (segment ℝ b z) E := by
  obtain ⟨G,o,d,free⟩ := h.open_avoid ha
  obtain ⟨z,⟨hz,clear⟩,hw⟩ := (d.inter_of_isOpen_left (h.avoid hb) o).exists_mem_open op ne
  exact ⟨z,hw,free z hz,clear⟩

#print axioms open_avoid
#print axioms avoid
#print axioms joint_avoid
#print axioms dense

end Thin

theorem no_local_separator {K A B : Set X} {x : X}
    (ac : IsClosed A) (bc : IsClosed B)
    (ar : closure (interior A) = A) (br : closure (interior B) = B)
    (cover : K = A ∪ B) (thin : Thin (A ∩ B)) (loc : LocalKernel K x) :
    x ∉ A ∩ B := by
  intro hit
  obtain ⟨U,W,o,hx,op,lim,vis⟩ := loc
  have pick {C : Set X} (reg : closure (interior C) = C) (mem : x ∈ C) :
      ∃ y ∈ U ∩ C, y ∉ A ∩ B := by
    have inside : x ∈ closure (U ∩ interior C) :=
      o.inter_closure ⟨hx,reg.symm ▸ mem⟩
    obtain ⟨y,free,hy,hc⟩ := thin.dense.exists_mem_open (o.inter isOpen_interior)
      (Nonempty.of_closure ⟨x,inside⟩)
    exact ⟨y,⟨hy,interior_subset hc⟩,free⟩
  obtain ⟨a,⟨au,ha⟩,fa⟩ := pick ar hit.1
  obtain ⟨b,⟨bu,hb⟩,fb⟩ := pick br hit.2
  obtain ⟨z,hz,az,bz⟩ := thin.joint_avoid fa fb op (Nonempty.of_closure ⟨x,lim⟩)
  have connected := IsPreconnected.union z (right_mem_segment ℝ a z) (right_mem_segment ℝ b z)
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
  have path : segment ℝ a z ∪ segment ℝ b z ⊆ A ∪ B := by
    have ae : a ∈ K := cover.symm.subset (Or.inl ha)
    have be : b ∈ K := cover.symm.subset (Or.inr hb)
    exact (union_subset (vis a ⟨au,ae⟩ z hz) (vis b ⟨bu,be⟩ z hz)).trans cover.subset
  obtain ⟨y,hy,common⟩ := isPreconnected_closed_iff.mp connected A B ac bc path
    ⟨a,Or.inl (left_mem_segment _ _ _),ha⟩ ⟨b,Or.inr (left_mem_segment _ _ _),hb⟩
  exact hy.elim (fun m => disjoint_left.mp az m common)
    (fun m => disjoint_left.mp bz m common)

#print axioms no_local_separator

end PolyHex.Prescribed
