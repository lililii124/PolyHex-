import InsertBase
import TrianglePlanes
import FacetGeometry

/-!
# Splitting a tetrahedron at an interior point

The child indexed by a retains the entire original face opposite a.
The inserted vertex is in slot zero. The remaining three slots
are indexed by the other vertices of the parent in increasing order.
-/

namespace PolyHex.Prescribed.CenterSplit
open Set Cubical
variable {w : Fin 4 → X} {v : X}

noncomputable def center (w : Fin 4 → X) : X :=
  StellarMap.evaluate w (fun _ => 1/4)

theorem center_rat (rat : ∀ i, RationalPoint (w i)) : RationalPoint (center w) :=
  Rational.eval_point rat (fun _ => ⟨1/4,by norm_num⟩)

open TrianglePlanes in
theorem center_mem (hw : AffineIndependent ℝ w) : center w ∈ interior (Tet w) := by
  let U := {x : X | ∀ i, d hw i < L hw i x}
  have o : IsOpen U := by
    rw [show U = _ from setOf_forall (fun i x => d hw i < L hw i x)]
    exact isOpen_iInter_of_finite (fun i =>
      isOpen_lt continuous_const (L hw i).continuous_of_finiteDimensional)
  have sub : U ⊆ Tet w := by
    intro x hx
    rw [Tet,← image_univ,face_test hw]
    exact ⟨fun i => (hx i).le,fun i h => (h (mem_univ i)).elim⟩
  have eq : bary hw (center w) = fun _ => 1/4 := by
    apply StellarMap.eval_unique hw
    · rw [mass]
      norm_num [Fin.sum_univ_four]
    · exact evaluation hw _
  apply interior_maximal sub o
  intro i
  rw [← sub_pos, equation,eq]
  norm_num

theorem frontier_face (hw : AffineIndependent ℝ w) (a : Fin 4) :
    opposite w a ⊆ frontier (Tet w) := by
  have f := (opposite_facet hw a).1
  exact fun _ hx => ⟨subset_closure (f.2.2.2.1 hx),
    fun hi => f.2.1 (FacetGeometry.extreme_interior f.2.2.2 hi hx)⟩

theorem visible (hv : v ∈ interior (Tet w)) : Cone.Visible (Tet w) v := by
  intro y hy t ht
  rcases ht.1.eq_or_lt with eq|pos
  · rw [← eq,sub_zero,one_smul,zero_smul,add_zero]
    exact hv
  · exact (convex_convexHull ℝ _).openSegment_interior_self_subset_interior hv hy
      ⟨1-t,t,sub_pos.mpr ht.2,pos,sub_add_cancel _ _,rfl⟩

variable (hw : AffineIndependent ℝ w) (hv : v ∈ interior (Tet w))
include hw hv

theorem miss (a : Fin 4) : v ∉ opposite w a :=
  fun h => (frontier_face hw a h).2 hv

theorem child (a : Fin 4) : insertTet w v a ∈ children w v :=
  Or.inr ⟨interior_subset hv,a,miss hw hv a,rfl⟩

theorem independent (a : Fin 4) : AffineIndependent ℝ (insertTet w v a) :=
  child_independent hw (child hw hv a)

theorem subset (a : Fin 4) : Tet (insertTet w v a) ⊆ Tet w :=
  child_sub (child hw hv a)

theorem cover (x : X) : x ∈ Tet w ↔ ∃ a, x ∈ Tet (insertTet w v a) := by
  rw [insertTet_cover hw (interior_subset hv)]
  exact ⟨fun ⟨a,_,h⟩ => ⟨a,h⟩,fun ⟨a,h⟩ => ⟨a,miss hw hv a,h⟩⟩

theorem injective : Function.Injective (fun a => Tet (insertTet w v a)) :=
  fun a b => insertTet_inj hw (interior_subset hv) a b (miss hw hv a) (miss hw hv b)

theorem trace (a : Fin 4) :
    Tet (insertTet w v a) ∩ frontier (Tet w) = opposite w a := by
  rw [insertTet_hull,← Cone.cone_hull v (opposite_facet hw a).1.2.2.1]
  exact Cone.cone_trace (finite_range w).isCompact_convexHull.isClosed
    (interior_subset hv) (visible hv) (frontier_face hw a)

theorem inter (a b : Fin 4) :
    Tet (insertTet w v a) ∩ Tet (insertTet w v b) =
      convexHull ℝ (insert v (opposite w a ∩ opposite w b)) := by
  have ca := (opposite_facet hw a).1.2.2.1
  have cb := (opposite_facet hw b).1.2.2.1
  rw [insertTet_hull,insertTet_hull,← Cone.cone_hull v ca,← Cone.cone_hull v cb,
    ← Cone.cone_hull v (ca.inter cb)]
  exact Cone.cone_inter (finite_range w).isCompact_convexHull.isClosed
    (visible hv) (frontier_face hw a) (frontier_face hw b)

/-- Exact slot of each inner interface on the first child. -/
theorem inner_slot (a : Fin 4) (k : Fin 3) :
    Tet (insertTet w v a) ∩ Tet (insertTet w v (a.succAbove k)) =
      opposite (insertTet w v a) k.succ := by
  let b := a.succAbove k
  let A := Tet (insertTet w v a)
  let B := Tet (insertTet w v b)
  have left := opposite_facet (independent hw hv a) k.succ
  have sub : opposite (insertTet w v a) k.succ ⊆ A ∩ B := by
    refine subset_inter left.1.2.2.2.1 (convexHull_min ?_ (convex_convexHull ℝ _))
    rintro _ ⟨j,⟨_,ne⟩,rfl⟩
    rcases Fin.eq_zero_or_eq_succ j with h | ⟨l,h⟩
    · subst j
      exact subset_convexHull ℝ _ ⟨0,rfl⟩
    · subst j
      have diff : a.succAbove l ≠ b := fun h => ne
        (congrArg Fin.succ (Fin.succAbove_right_injective h))
      have hit := (opposite_vertex hw _ b).mpr diff
      exact ((trace hw hv b).symm.subset hit).1
  have proper : ProperFace A (A ∩ B) := by
    refine ⟨left.1.1.mono sub,?_,(convex_convexHull ℝ _).inter (convex_convexHull ℝ _),
      insertTet_contact hw (interior_subset hv) a b (miss hw hv a) (miss hw hv b)⟩
    intro eq
    have va := (opposite_vertex hw _ a).mpr (Fin.succAbove_ne a k)
    have vb := eq.symm.subset ((trace hw hv a).symm.subset va).1
    exact (opposite_vertex hw b b).mp
      ((trace hw hv b).subset ⟨vb.2,frontier_face hw a va⟩) rfl
  exact (left.2 _ proper sub).symm

theorem inner_left {a b : Fin 4} (hab : a ≠ b) :
    Facet (Tet (insertTet w v a)) (Tet (insertTet w v a) ∩ Tet (insertTet w v b)) := by
  have h : b ∈ range a.succAbove := by rw [Fin.range_succAbove]; exact hab.symm
  obtain ⟨k,rfl⟩ := h
  rw [inner_slot hw hv]
  exact opposite_facet (independent hw hv a) _

theorem inner {a b : Fin 4} (hab : a ≠ b) :
    Facet (Tet (insertTet w v a)) (Tet (insertTet w v a) ∩ Tet (insertTet w v b)) ∧
    Facet (Tet (insertTet w v b)) (Tet (insertTet w v a) ∩ Tet (insertTet w v b)) := by
  refine ⟨inner_left hw hv hab,?_⟩
  rw [inter_comm]
  exact inner_left hw hv hab.symm

theorem outer (a : Fin 4) : Facet (Tet (insertTet w v a)) (opposite w a) := by
  rw [← insert_opposite w v a]
  exact opposite_facet (independent hw hv a) _

omit hw hv in
theorem rational (rat : ∀ i, RationalPoint (w i)) (rv : RationalPoint v)
    (a j : Fin 4) : RationalPoint (insertTet w v a j) := by
  exact Fin.cases rv (fun k => rat (a.succAbove k)) j

#print axioms center_rat
#print axioms center_mem
#print axioms frontier_face
#print axioms visible
#print axioms miss
#print axioms child
#print axioms independent
#print axioms subset
#print axioms cover
#print axioms injective
#print axioms trace
#print axioms inter
#print axioms inner_slot
#print axioms inner_left
#print axioms inner
#print axioms outer
#print axioms rational

end PolyHex.Prescribed.CenterSplit
