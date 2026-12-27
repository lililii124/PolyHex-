import ApertureCover
import CenterSplit

/-!
# The two passages through a reference tetrahedron

The fixed case keeps vertex zero marked. The moving case carries the
mark from vertex two to vertex three.
-/

namespace PolyHex.TetPassage
open Cubical Set Prescribed
noncomputable section

abbrev v := Frame.referenceTetra

def entry (moving : Bool) : Fin 3 → X :=
  if moving then ![v 2,v 0,v 1] else ![v 0,v 1,v 2]

def exit (moving : Bool) : Fin 3 → X :=
  if moving then ![v 3,v 0,v 1] else ![v 0,v 1,v 3]

def solid (moving : Bool) : Set X :=
  convexHull ℝ (Aperture.cap (entry moving) ∪ Aperture.cap (exit moving))

open TrianglePlanes

theorem ind : AffineIndependent ℝ v := Frame.referenceTetra_independent

theorem entry_range (moving : Bool) : range (entry moving) = v '' (univ \ {3}) := by
  let idx : Fin 3 → Fin 4 := if moving then ![2,0,1] else ![0,1,2]
  have eq : entry moving = v ∘ idx := by
    funext i
    cases moving <;> fin_cases i <;> rfl
  have idx_range : range idx = univ \ {3} := by
    ext i
    change (∃ j, idx j = i) ↔ i ∈ univ ∧ i ∉ ({3} : Set (Fin 4))
    rw [and_iff_right (mem_univ i)]
    change (∃ j, idx j = i) ↔ i ≠ 3
    unfold idx
    cases moving <;> fin_cases i <;> decide
  rw [eq,range_comp,idx_range]

theorem exit_range (moving : Bool) : range (exit moving) = v '' (univ \ {2}) := by
  let idx : Fin 3 → Fin 4 := if moving then ![3,0,1] else ![0,1,3]
  have eq : exit moving = v ∘ idx := by
    funext i
    cases moving <;> fin_cases i <;> rfl
  have idx_range : range idx = univ \ {2} := by
    ext i
    change (∃ j, idx j = i) ↔ i ∈ univ ∧ i ∉ ({2} : Set (Fin 4))
    rw [and_iff_right (mem_univ i)]
    change (∃ j, idx j = i) ↔ i ≠ 2
    unfold idx
    cases moving <;> fin_cases i <;> decide
  rw [eq,range_comp,idx_range]

theorem entry_face (moving : Bool) : Tri (entry moving) = opposite v 3 := by
  rw [Tri,entry_range,opposite]

theorem exit_face (moving : Bool) : Tri (exit moving) = opposite v 2 := by
  rw [Tri,exit_range,opposite]

theorem entry_sub (moving : Bool) : Aperture.cap (entry moving) ⊆ opposite v 3 :=
  (Aperture.cap_sub _).trans (entry_face moving).subset

theorem exit_sub (moving : Bool) : Aperture.cap (exit moving) ⊆ opposite v 2 :=
  (Aperture.cap_sub _).trans (exit_face moving).subset

theorem subset (moving : Bool) : solid moving ⊆ Tet v :=
  convexHull_min (union_subset ((entry_sub moving).trans (opposite_facet ind 3).1.2.2.2.1)
    ((exit_sub moving).trans (opposite_facet ind 2).1.2.2.2.1)) (convex_convexHull ℝ _)

/-- Every point of a cap satisfies each of the three nonincident
    tetrahedral facet inequalities strictly. -/
theorem strict_cap {t : Fin 3 → X} {a k : Fin 4} (h : range t = v '' (univ \ {a}))
    (ne : k ≠ a) : Aperture.cap t ⊆ {x | d ind k < L ind k x} := by
  apply convexHull_min _ (convex_halfSpace_gt (L ind k).isLinear _)
  rintro _ ⟨j,rfl⟩
  have nn (i : Fin 3) : d ind k ≤ L ind k (t i) := by
    obtain ⟨b,_,e⟩ := h.subset (mem_range_self i)
    rw [← e,← sub_nonneg,equation,bary_vertex]
    split <;> simp
  have pos : ∃ i : Fin 3, d ind k < L ind k (t i) := by
    obtain ⟨i,e⟩ := h.symm.subset (show v k ∈ v '' (univ \ {a}) from
      ⟨k,⟨mem_univ _,ne⟩,rfl⟩)
    exact ⟨i,by rw [e,← sub_pos,equation,bary_vertex,if_pos rfl]; exact one_pos⟩
  change d ind k < L ind k (Aperture.corner t j)
  rw [Aperture.corner,StellarMap.evaluate_apply,map_sum]
  simp only [map_smul,smul_eq_mul]
  calc
    d ind k = ∑ i, Aperture.coeff j i * d ind k := by
      rw [← Finset.sum_mul,Aperture.coeff_sum,one_mul]
    _ < _ := by
      obtain ⟨i,hi⟩ := pos
      exact Finset.sum_lt_sum
        (fun a _ => mul_le_mul_of_nonneg_left (nn a) (Aperture.coeff_pos j a).le)
        ⟨i,Finset.mem_univ _,mul_lt_mul_of_pos_left hi (Aperture.coeff_pos j i)⟩

theorem misses {t : Fin 3 → X} {a k : Fin 4} (h : range t = v '' (univ \ {a}))
    (ne : k ≠ a) : Disjoint (Aperture.cap t) (opposite v k) := by
  refine disjoint_left.mpr ?_
  intro x hx hk
  have eq := ((face_test ind x _).mp hk).2 k (fun u => u.2 rfl)
  exact (strict_cap h ne hx : d ind k < L ind k x).ne eq.symm

theorem separate (moving : Bool) :
    Disjoint (Aperture.cap (entry moving)) (Aperture.cap (exit moving)) :=
  (misses (entry_range moving) (by decide : (2 : Fin 4) ≠ 3)).mono_right (exit_sub moving)

/-- Every frontier point of a nondegenerate tetrahedron has a zero
    barycentric coordinate. -/
theorem frontier_slot {w : Fin 4 → X} (hw : AffineIndependent ℝ w)
    {x : X} (hx : x ∈ frontier (Tet w)) : ∃ k, x ∈ opposite w k := by
  have mem : x ∈ Tet w := (finite_range w).isCompact_convexHull.isClosed.frontier_subset hx
  rw [Tet,← image_univ,face_test hw] at mem
  by_cases h : ∀ i, d hw i < L hw i x
  · let U := {y : X | ∀ i, d hw i < L hw i y}
    have op : IsOpen U := by
      rw [show U = _ from setOf_forall (fun i y => d hw i < L hw i y)]
      exact isOpen_iInter_of_finite (fun i =>
        isOpen_lt continuous_const (L hw i).continuous_of_finiteDimensional)
    have sub : U ⊆ Tet w := by
      intro y hy
      rw [Tet,← image_univ,face_test hw]
      exact ⟨fun i => (hy i).le,fun i hi => (hi (mem_univ i)).elim⟩
    exact (hx.2 (interior_maximal sub op h)).elim
  obtain ⟨k,hk⟩ := not_forall.mp h
  refine ⟨k,(face_test hw x _).mpr ⟨mem.1,?_⟩⟩
  intro j hj
  have eq : j = k := by_contra (fun ne => hj ⟨mem_univ _,ne⟩)
  exact eq.symm ▸ le_antisymm (le_of_not_gt hk) (mem.1 k)

/-- A supporting face of the parent is generated by just those cap
    points which already lie on it. -/
theorem face_hull (moving : Bool) (k : Fin 4) :
    solid moving ∩ opposite v k = convexHull ℝ
      ((Aperture.cap (entry moving) ∪ Aperture.cap (exit moving)) ∩ opposite v k) := by
  have e := (opposite_facet ind k).1.2.2.2
  have ex : IsExtreme ℝ (solid moving) (solid moving ∩ opposite v k) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy z hz line
    have both := e.2 (subset moving hx) (subset moving hy) hz.2 line
    exact ⟨⟨hx,both.1⟩,hy,both.2⟩
  have cv : Convex ℝ (solid moving ∩ opposite v k) :=
    (convex_convexHull ℝ _).inter (opposite_facet ind k).1.2.2.1
  rw [PyramidFaces.generated_by_vertices cv ex,← inter_assoc,
    inter_eq_self_of_subset_left (show _ ⊆ solid moving from subset_convexHull ℝ _)]

theorem entry_trace (moving : Bool) :
    solid moving ∩ opposite v 3 = Aperture.cap (entry moving) := by
  rw [face_hull,union_inter_distrib_right,inter_eq_self_of_subset_left (entry_sub moving),
    disjoint_iff_inter_eq_empty.mp (misses (exit_range moving) (by decide : (3:Fin 4) ≠ 2)),
    union_empty,Aperture.cap,(convex_convexHull ℝ _).convexHull_eq]

theorem exit_trace (moving : Bool) :
    solid moving ∩ opposite v 2 = Aperture.cap (exit moving) := by
  rw [face_hull,union_inter_distrib_right,inter_eq_self_of_subset_left (exit_sub moving),
    disjoint_iff_inter_eq_empty.mp (misses (entry_range moving) (by decide : (2:Fin 4) ≠ 3)),
    empty_union,Aperture.cap,(convex_convexHull ℝ _).convexHull_eq]

theorem other_trace (moving : Bool) {k : Fin 4} (h3 : k ≠ 3) (h2 : k ≠ 2) :
    solid moving ∩ opposite v k = ∅ := by
  rw [face_hull,union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp
    (misses (entry_range moving) h3),disjoint_iff_inter_eq_empty.mp
    (misses (exit_range moving) h2),empty_union,convexHull_empty]

theorem trace (moving : Bool) :
    solid moving ∩ frontier (Tet v) =
      Aperture.cap (entry moving) ∪ Aperture.cap (exit moving) := by
  refine Set.Subset.antisymm ?_ (subset_inter (subset_convexHull ℝ _)
    (union_subset ((entry_sub moving).trans (CenterSplit.frontier_face ind 3))
      ((exit_sub moving).trans (CenterSplit.frontier_face ind 2))))
  rintro x ⟨h,hx⟩
  obtain ⟨k,hk⟩ := frontier_slot ind hx
  by_cases h3 : k = 3
  · exact Or.inl ((entry_trace moving).subset ⟨h,h3 ▸ hk⟩)
  by_cases h2 : k = 2
  · exact Or.inr ((exit_trace moving).subset ⟨h,h2 ▸ hk⟩)
  exact ((other_trace moving h3 h2).subset (show x ∈ _ from ⟨h,hk⟩)).elim

#print axioms ind
#print axioms frontier_slot
#print axioms face_hull
#print axioms entry_trace
#print axioms exit_trace
#print axioms other_trace
#print axioms trace
#print axioms entry_range
#print axioms exit_range
#print axioms entry_face
#print axioms exit_face
#print axioms entry_sub
#print axioms exit_sub
#print axioms subset
#print axioms strict_cap
#print axioms misses
#print axioms separate
#print axioms entry
#print axioms exit
#print axioms solid

end
end PolyHex.TetPassage
