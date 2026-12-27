import TrianglePlanes
import RationalVertex
import BoundaryTriangles

/-!
# An arrangement adapted to an arbitrary prescribed surface

No visibility hypothesis is used. Every original triangle cuts an extreme
subset out of every retained closed chamber, including contacts confined
to an edge or a vertex. New vertices on the boundary are allowed here.
-/
namespace PolyHex.CutGrid
open Set Prescribed Cubical PlaneCut Rational
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

abbrev Index (F : ℕ) := (Fin F × Bool) × Fin 4

structure Planes (Q : Grid K F q) (diag : Fin F → Bool) where
  form : Index F → X →ₗ[ℝ] ℝ
  offset : Index F → ℝ
  nz : ∀ i, form i ≠ 0
  triangle : ∀ j x, x ∈ Q.triangle diag j ↔
    (∀ i, offset (j,i) ≤ form (j,i) x) ∧ form (j,0) x = offset (j,0)
  rational : Q.Rational → ∀ i, Scalar (offset i) ∧ ∀ x, RationalPoint x → Scalar (form i x)

theorem make (Q : Grid K F q) (diag : Fin F → Bool) : Nonempty (Planes Q diag) := by
  let t := fun j : Fin F × Bool => halfTriple (Q.quad j.1) (diag j.1) j.2
  have ind (j) : AffineIndependent ℝ (t j) := half_independent _ _ _
  choose z rz hi using fun j => TrianglePlanes.fourth (t j) (ind j)
  refine ⟨⟨fun i => TrianglePlanes.L (hi i.1) i.2,
    fun i => TrianglePlanes.d (hi i.1) i.2,
    fun i => TrianglePlanes.nonzero (hi i.1) i.2,?_,?_⟩⟩
  · intro j x
    have eq : Tri (t j) = Q.triangle diag j := half_hull _ _ _
    rw [← eq]
    exact TrianglePlanes.base_test (hi j) x
  · intro h i
    apply TrianglePlanes.plane_rat (hi i.1) _ i.2
    intro j
    refine Fin.cases ?_ ?_ j
    · exact rz i.1
    · intro a
      rw [Fin.cons_succ]
      exact half_rational Q h _ _ _ a

namespace Planes
variable (P : Planes Q diag)

abbrev Region (s : Index F → Bool) := cell P.form P.offset s

theorem on_frontier (x : X) (hx : x ∈ frontier K) : ∃ i, P.form i x = P.offset i := by
  obtain ⟨j,hj⟩ := (Q.triangle_skin diag x).mp hx
  exact ⟨(j,0),((P.triangle j x).mp hj).2⟩

theorem decomposition (d : Domain K) : Decomposition K P.form P.offset :=
  decompose _ _ d P.nz P.on_frontier

theorem rational_vertex (r : Q.Rational) (s) {x : X}
    (e : x ∈ (P.Region s).extremePoints ℝ) : RationalPoint x :=
  RationalVertex.extreme (fun i => (P.rational r i).2) (fun i => (P.rational r i).1) e

/-- On a negative chamber, any nonnegative contact is in the plane.
    On a positive chamber, the inequality holds everywhere. -/
theorem contact_test (s : Index F → Bool) (i : Index F) {x y z}
    (hx : x ∈ P.Region s) (hy : y ∈ P.Region s) (hz : z ∈ P.Region s)
    (hit : P.offset i ≤ P.form i z) (seg : z ∈ openSegment ℝ x y) :
    P.offset i ≤ P.form i x ∧ P.offset i ≤ P.form i y := by
  have u := hx i
  have v := hy i
  cases h : s i with
  | true =>
    simp only [normal,level,h,if_true] at u v
    exact ⟨u,v⟩
  | false =>
    have w := hz i
    simp only [normal,level,h,Bool.false_eq_true,if_false,LinearMap.neg_apply,
      neg_le_neg_iff] at w
    have a := (cell_extreme P.form P.offset s i).2 hx hy ⟨hz,le_antisymm w hit⟩ seg
    exact ⟨le_of_eq (Eq.symm a.1.2),le_of_eq (Eq.symm a.2.2)⟩

theorem trace (s : Index F → Bool) (j : Fin F × Bool) :
    IsExtreme ℝ (P.Region s) (P.Region s ∩ Q.triangle diag j) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz line
  obtain ⟨inside,plane⟩ := (P.triangle j z).mp hz.2
  have p := (cell_extreme _ _ s (j,0)).2 hx hy ⟨hz.1,plane⟩ line
  have w (i) := P.contact_test s (j,i) hx hy hz.1 (inside i) line
  exact ⟨⟨hx,(P.triangle j x).mpr ⟨fun i => (w i).1,p.1.2⟩⟩,
    hy,(P.triangle j y).mpr ⟨fun i => (w i).2,p.2.2⟩⟩

theorem boundary_cover (d : Domain K) (j : Fin F × Bool) :
    Q.triangle diag j = ⋃ s : {s // Active K P.form P.offset s},
      (P.Region s.val ∩ Q.triangle diag j) := by
  have sub : Q.triangle diag j ⊆ K :=
    fun x hx => d.compact.isClosed.frontier_subset ((Q.triangle_skin diag x).mpr ⟨j,hx⟩)
  rw [← iUnion_inter,show (⋃ s : {s // Active K P.form P.offset s},
      P.Region s.val) = K from (P.decomposition d).cover]
  exact (inter_eq_self_of_subset_right sub).symm

end Planes

/-- There are at most 8F indexed planes, with repetition allowed. -/
theorem plane_count (F : ℕ) : Fintype.card (Index F) = 8*F := by
  simp only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega

#print axioms make
#print axioms Planes.on_frontier
#print axioms Planes.decomposition
#print axioms Planes.rational_vertex
#print axioms Planes.contact_test
#print axioms Planes.trace
#print axioms Planes.boundary_cover
#print axioms plane_count

end PolyHex.CutGrid
