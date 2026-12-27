import TrianglePlanes
import TriBudget
import ThinBarrier
import NoncollinearSites
import FacetGeometry

/-!
# A coverage test for tetrahedra in a convex parent

Any gap has an interior frontier point away from every edge. At that
point each incident tetrahedron has only one active supporting plane.
Reflection in the point sends a sufficiently close uncovered point
strictly into every incident tetrahedron. Sealing the active face
supplies a second tetrahedron, contradicting disjoint interiors.
-/
namespace PolyHex.Prescribed
open Set Cubical

namespace TetSeal
open TrianglePlanes

variable {ι : Type} {v : Fin 4 → X} {x : X}

private theorem weak (h : AffineIndependent ℝ v) :
    x ∈ Tet v ↔ ∀ i, d h i ≤ L h i x := by
  simpa only [image_univ,mem_univ,not_true_eq_false,IsEmpty.forall_iff,forall_const,and_true,Tet]
    using face_test h x univ

private theorem strict (h : AffineIndependent ℝ v)
    (hx : ∀ i, d h i < L h i x) : x ∈ interior (Tet v) := by
  let U := {y : X | ∀ i, d h i < L h i y}
  have op : IsOpen U := by
    rw [show U = _ from setOf_forall _]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (L h i).continuous_of_finiteDimensional
  exact interior_maximal (show U ⊆ Tet v from fun _ hy =>
    (weak h).mpr fun i => (hy i).le) op hx

theorem boundary (h : AffineIndependent ℝ v)
    (hx : x ∈ Tet v) (miss : x ∉ interior (Tet v)) :
    ∃ k, x ∈ opposite v k := by
  have le := (weak h).mp hx
  obtain ⟨k,hk⟩ := not_forall.mp (mt (strict h (x:=x)) miss)
  refine ⟨k,(face_test h x _).mpr ⟨le,?_⟩⟩
  intro i hi
  have eq : i = k := by_contra (fun n => hi ⟨mem_univ i,n⟩)
  subst i
  exact le_antisymm (not_lt.mp hk) (le k)

def edges (a : ι → Fin 4 → X) : Set X :=
  {y | ∃ i k l, y ∈ convexHull ℝ ({a i k,a i l} : Set X)}

theorem thin_edges [Finite ι] (a : ι → Fin 4 → X) : Thin (edges a) := by
  let B (p : ι × Fin 4 × Fin 4) : Set X :=
    convexHull ℝ ({a p.1 p.2.1,a p.1 p.2.2} : Set X)
  refine ⟨range B,finite_range B,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact collinear_of_span (collinear_pair ℝ _ _) (convexHull_subset_affineSpan _)
  · rintro y ⟨i,k,l,hy⟩
    exact mem_sUnion.mpr ⟨B (i,k,l),mem_range_self _,hy⟩

private theorem one_plane (a : ι → Fin 4 → X) (i : ι) (h : AffineIndependent ℝ (a i))
    (hx : x ∈ Tet (a i)) (free : x ∉ edges a) {k l : Fin 4}
    (hk : L h k x = d h k) (hl : L h l x = d h l) : k = l := by
  by_contra ne
  obtain ⟨u,w,remain⟩ := (by decide : ∀ k l : Fin 4, k ≠ l →
    ∃ u w : Fin 4, ∀ j, j ≠ k → j ≠ l → j = u ∨ j = w) k l ne
  let I := {j : Fin 4 | j ≠ k ∧ j ≠ l}
  have face : x ∈ convexHull ℝ (a i '' I) := by
    refine (face_test h x I).mpr ⟨(weak h).mp hx,?_⟩
    intro j bad
    by_cases e : j = k
    · exact e.symm ▸ hk
    · have eq : j = l := by_contra (fun n => bad ⟨e,n⟩)
      exact eq.symm ▸ hl
  apply free
  refine ⟨i,u,w,convexHull_mono ?_ face⟩
  rintro _ ⟨j,hj,rfl⟩
  rcases remain j hj.1 hj.2 with rfl|rfl <;> simp

private theorem reflect_near (a : ι → Fin 4 → X) (i : ι)
    (h : AffineIndependent ℝ (a i)) (hx : x ∈ Tet (a i)) (free : x ∉ edges a) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ y ∈ U, y ∉ Tet (a i) → x + x - y ∈ interior (Tet (a i)) := by
  let J := {k : Fin 4 // d h k < L h k x}
  let U : Set X := ⋂ k : J, {y | d h k.val < L h k.val y}
  have op : IsOpen U := isOpen_iInter_of_finite fun k =>
    isOpen_lt continuous_const (L h k.val).continuous_of_finiteDimensional
  have xu : x ∈ U := mem_iInter.mpr fun k => k.property
  let f : X → X := fun y => x + x - y
  have cont : Continuous f := continuous_const.sub continuous_id
  refine ⟨U ∩ f ⁻¹' U,op.inter (op.preimage cont),⟨xu,?_⟩,?_⟩
  · simpa only [mem_preimage,f,add_sub_cancel_right] using xu
  rintro y ⟨yu,ry⟩ outside
  obtain ⟨k,hk⟩ := not_forall.mp (mt (weak h).mpr outside)
  have le := (weak h).mp hx
  have eq : L h k x = d h k := ((le k).eq_or_lt.resolve_right
    (fun p => hk (show d h k < L h k y from mem_iInter.mp yu ⟨k,p⟩).le)).symm
  apply strict h
  intro l
  rcases (le l).eq_or_lt with active|lt
  · have same := one_plane a i h hx free eq active.symm
    subst l
    rw [map_sub,map_add,eq]
    linarith only [not_le.mp hk]
  · exact mem_iInter.mp (show f y ∈ U from ry) ⟨l,lt⟩

theorem inside_pair (a : ι → Fin 4 → X)
    (ind : ∀ i, AffineIndependent ℝ (a i))
    (meet : ∀ i j, IsExtreme ℝ (Tet (a i)) (Tet (a i) ∩ Tet (a j)))
    (unique : Function.Injective (fun i => Tet (a i)))
    (free : x ∉ edges a) {i j : ι} (ne : j ≠ i)
    (hi : x ∈ Tet (a i)) (hj : x ∈ Tet (a j)) :
    x ∈ interior (⋃ k, Tet (a k)) := by
  obtain ⟨U,ou,xu,left⟩ := reflect_near a i (ind i) hi free
  obtain ⟨V,ov,xv,right⟩ := reflect_near a j (ind j) hj free
  refine interior_maximal ?_ (ou.inter ov) ⟨xu,xv⟩
  rintro y ⟨yu,yv⟩
  by_contra out
  have l := left y yu (fun h => out (mem_iUnion.mpr ⟨i,h⟩))
  have r := right y yv (fun h => out (mem_iUnion.mpr ⟨j,h⟩))
  have e := FacetGeometry.extreme_interior (meet i j) l ⟨interior_subset l,interior_subset r⟩
  have f := FacetGeometry.extreme_interior (meet j i) r ⟨interior_subset r,interior_subset l⟩
  exact ne (unique (f.symm.trans ((inter_comm _ _).trans e)))

end TetSeal

open TetSeal in
theorem sealed_cover {ι : Type} [Finite ι] [Nonempty ι] {P : Set X}
    (a : ι → Fin 4 → X) (cv : Convex ℝ P)
    (inside : ∀ i, Tet (a i) ⊆ P) (ind : ∀ i, AffineIndependent ℝ (a i))
    (meet : ∀ i j, IsExtreme ℝ (Tet (a i)) (Tet (a i) ∩ Tet (a j)))
    (unique : Function.Injective (fun i => Tet (a i)))
    (hs : ∀ i k, opposite (a i) k ⊆ frontier P ∨
      ∃ j, j ≠ i ∧ opposite (a i) k ⊆ Tet (a j)) :
    (⋃ i, Tet (a i)) = P := by
  let A := ⋃ i, Tet (a i)
  have sub : A ⊆ P := iUnion_subset inside
  have inc (i : ι) : Tet (a i) ⊆ A := subset_iUnion (fun j => Tet (a j)) i
  have cl : IsClosed A := isClosed_iUnion_of_finite fun i =>
    (finite_range (a i)).isClosed_convexHull
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have full : (interior (Tet (a i₀))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((ind i₀).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))
  have thin := thin_edges a
  obtain ⟨w,free,hw⟩ := thin.dense.exists_mem_open isOpen_interior full
  have wa := interior_subset (interior_mono (inc i₀) hw)
  have wp := interior_mono (inside i₀) hw
  have all : interior P ⊆ A := by
    intro y hy
    by_contra no
    obtain ⟨z,clear,zp,za⟩ := (thin.avoid free).exists_mem_open
      (isOpen_interior.sdiff cl) ⟨y,hy,no⟩
    have path : segment ℝ w z ⊆ interior P := cv.interior.segment_subset wp zp
    have cover : segment ℝ w z ⊆ A ∪ (interior A)ᶜ := by
      intro x _
      by_cases hit : x ∈ A
      · exact Or.inl hit
      · exact Or.inr fun h => hit (interior_subset h)
    obtain ⟨x,seg,xa,miss⟩ := isPreconnected_closed_iff.mp
      (convex_segment w z).isPreconnected A (interior A)ᶜ cl isOpen_interior.isClosed_compl
      cover ⟨w,left_mem_segment ℝ w z,wa⟩
      ⟨z,right_mem_segment ℝ w z,fun t => za (interior_subset t)⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp xa
    obtain ⟨k,hk⟩ := boundary (ind i) hi (fun t => miss (interior_mono (inc i) t))
    rcases hs i k with outer|⟨j,ne,shared⟩
    · exact (outer hk).2 (path seg)
    · exact miss (inside_pair a ind meet unique (disjoint_left.mp clear seg) ne hi (shared hk))
  refine Subset.antisymm sub ?_
  intro y hy
  exact closure_minimal ((cv.openSegment_interior_self_subset_interior wp hy).trans all) cl
    (segment_subset_closure_openSegment (right_mem_segment ℝ w y))

#print axioms sealed_cover
end PolyHex.Prescribed
