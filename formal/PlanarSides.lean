import PlanarFan
import Mathlib.Analysis.Convex.Normed

/-!
# The base pieces of a planar fan

The last-point condition excludes the apex from the affine span of
each base. In the common plane each nonempty base is therefore a
segment, possibly a singleton, whose endpoints are original vertices.
-/

namespace PolyHex.Prescribed.PlanarFan
open Set Cubical
variable {I : Type} (P : PlanarFan I)

/-- If v lay in the affine span, one point of the base would lie
    strictly between v and a second point of the same base. -/
theorem v_not_span (i : I) : P.v ∉ affineSpan ℝ (P.B i) := by
  intro mem
  have span : P.v ∈ affineSpan ℝ (range (Subtype.val : ↥(P.B i) → X)) := by
    rw [Subtype.range_val]
    exact mem
  obtain ⟨y,hy,t,ht,hx⟩ := ConeSimplex.span_witness span
  rw [Subtype.range_val,(P.convex i).convexHull_eq] at hy hx
  exact P.last i _ hx y (P.base_sub i hy)
    ⟨1-t,t,sub_pos.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩

theorem base_collinear (i : I) : Collinear ℝ (P.B i) := by
  rcases (P.B i).eq_empty_or_nonempty with empty | ne
  · rw [empty]
    exact collinear_empty ℝ X
  have strict : affineSpan ℝ (P.B i) < affineSpan ℝ (Tri P.frame) := by
    refine lt_of_le_not_le (affineSpan_mono ℝ ((P.base_sub i).trans P.planar)) ?_
    exact fun h => P.v_not_span i (h (subset_affineSpan ℝ _ P.member))
  have dim := Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty strict ((affineSpan_nonempty ℝ).mpr ne))
  rw [Tri,affineSpan_convexHull,direction_affineSpan,direction_affineSpan,
    P.independent.finrank_vectorSpan (n := 2) (Fintype.card_fin 3)] at dim
  exact collinear_iff_finrank_le_one.mpr (Nat.le_of_lt_succ dim)

/-- A diameter pair in a finite collinear set spans the entire hull.
    Both endpoints are selected from the generating set itself. -/
private theorem diameter_segment {V : Set X} (fin : V.Finite) (ne : V.Nonempty)
    (line : Collinear ℝ V) : ∃ x ∈ V, ∃ y ∈ V, convexHull ℝ V = segment ℝ x y := by
  obtain ⟨⟨x,y⟩,⟨hx,hy⟩,hm⟩ := Set.exists_max_image (V ×ˢ V)
    (fun p => dist p.1 p.2) (fin.prod fin) (ne.prod ne)
  have diam (a b) (ha : a ∈ V) (hb : b ∈ V) : dist a b ≤ dist x y := hm (a,b) ⟨ha,hb⟩
  refine ⟨x,hx,y,hy,Set.Subset.antisymm (convexHull_min ?_ (convex_segment x y))
    ((convex_convexHull ℝ V).segment_subset (subset_convexHull ℝ V hx)
      (subset_convexHull ℝ V hy))⟩
  intro z hz
  have col : Collinear ℝ ({x,z,y} : Set X) :=
    line.subset (insert_subset hx (insert_subset hz (singleton_subset_iff.mpr hy)))
  rcases col.wbtw_or_wbtw_or_wbtw with mid | right | left
  · exact mid.mem_segment
  · have bound := diam z x hz hx
    rw [← right.dist_add_dist, dist_comm y x] at bound
    have eq : z = y := dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
    exact eq.symm ▸ right_mem_segment ℝ x y
  · have bound := diam y z hy hz
    rw [← left.dist_add_dist, dist_comm y x] at bound
    have eq : x = z := dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg)
    exact eq ▸ left_mem_segment ℝ x y

theorem base_segment (i : I) (ne : (P.B i).Nonempty) :
    ∃ x ∈ P.R, ∃ y ∈ P.R, P.B i = segment ℝ x y := by
  have nonempty : (P.R ∩ P.B i).Nonempty := by
    rw [P.bases i] at ne
    exact convexHull_nonempty_iff.mp ne
  obtain ⟨x,hx,y,hy,eq⟩ := diameter_segment (P.finite.inter_of_left _) nonempty
    ((P.base_collinear i).subset inter_subset_right)
  exact ⟨x,hx.1,y,hy.1,(P.bases i).trans eq⟩

theorem base_cases (i : I) (ne : (P.B i).Nonempty) :
    (∃ x ∈ P.R, P.B i = {x}) ∨
    (∃ x ∈ P.R, ∃ y ∈ P.R, x ≠ y ∧ P.B i = segment ℝ x y) := by
  obtain ⟨x,hx,y,hy,eq⟩ := P.base_segment i ne
  by_cases same : x = y
  · subst y
    exact Or.inl ⟨x,hx,eq.trans (segment_same ℝ x)⟩
  · exact Or.inr ⟨x,hx,y,hy,same,eq⟩

/-- A nondegenerate side and the apex span a nondegenerate triangle. -/
theorem side_independent (i : I) {x y : X} (hx : x ∈ P.B i) (hy : y ∈ P.B i)
    (ne : x ≠ y) : AffineIndependent ℝ ![P.v,x,y] := by
  apply affineIndependent_iff_not_collinear_set.mpr
  intro col
  have sub : ({x,y} : Set X) ⊆ P.B i := insert_subset hx (singleton_subset_iff.mpr hy)
  apply P.v_not_span i
  apply affineSpan_mono ℝ sub
  exact col.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ne

#print axioms v_not_span
#print axioms base_collinear
#print axioms base_segment
#print axioms base_cases
#print axioms side_independent

end PolyHex.Prescribed.PlanarFan
