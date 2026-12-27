import TriBudget
import FlagContact

/-!
# Transport of a mark across a tetrahedron

A mark is an actual extreme point of the closed face. This keeps the
identification across neighboring cells independent of local orderings.
The transposition of the two omitted corners restricts to a bijection
of the incoming and outgoing vertex sets.
-/
namespace PolyHex.Prescribed
open Set Cubical

abbrev Mark (S : Set X) := ↥(S.extremePoints ℝ)

/-- The mark stays in place on the common edge. Otherwise both marks
    must be off the opposite face. -/
def PairedMark {S T : Set X} (x : Mark S) (y : Mark T) : Prop :=
  x.val = y.val ∨ (x.val ∉ T ∧ y.val ∉ S)

variable {v : Fin 4 → X} {S T : Set X}

theorem PairedMark.symm {x : Mark S} {y : Mark T} (h : PairedMark x y) :
    PairedMark y x :=
  h.elim (fun e => Or.inl e.symm) (fun p => Or.inr p.symm)

theorem PairedMark.fixed {x : Mark S} {y : Mark T} (h : PairedMark x y)
    (hit : x.val ∈ T) : x.val = y.val :=
  h.resolve_right (fun out => out.1 hit)

theorem opposite_marks (hi : AffineIndependent ℝ v) (i : Fin 4) :
    (opposite v i).extremePoints ℝ = range v \ {v i} := by
  ext x
  constructor
  · intro hx
    have h := (opposite_facet hi i).1.2.2.2.extremePoints_subset_extremePoints hx
    rw [Tet,FlagContact.simplex_vertices hi] at h
    exact ⟨h,fun eq => (opposite_vertex hi i i).mp
      ((show x = v i from eq) ▸ hx.1) rfl⟩
  · rintro ⟨⟨a,rfl⟩,ne⟩
    have mem := (opposite_vertex hi a i).mpr (fun eq => ne (congrArg v eq))
    apply inter_extremePoints_subset_extremePoints_of_subset (opposite_facet hi i).1.2.2.2.1
    rw [Tet,FlagContact.simplex_vertices hi]
    exact ⟨mem,mem_range_self _⟩

theorem facet_mark_count (hi : AffineIndependent ℝ v) (s : Facet (Tet v) S) :
    (S.extremePoints ℝ).ncard = 3 := by
  obtain ⟨i,rfl,_⟩ := (tet_facet_iff hi S).mp s
  rw [opposite_marks hi,ncard_diff_singleton_of_mem (mem_range_self i) (finite_range v),
    ← image_univ,ncard_image_of_injective _ hi.injective,ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin]

private theorem outside_corner (hi : AffineIndependent ℝ v)
    (s : Facet (Tet v) S) {x : X} (hx : x ∈ range v) (ne : x ∉ S) :
    ∀ y ∈ range v, y ∉ S → x = y := by
  obtain ⟨i,rfl,_⟩ := (tet_facet_iff hi S).mp s
  have omitted {z : X} (hz : z ∈ range v) (miss : z ∉ opposite v i) : z = v i := by
    obtain ⟨a,rfl⟩ := hz
    exact congrArg v (by_contra (fun h => miss ((opposite_vertex hi _ _).mpr h)))
  exact fun _ hy out => (omitted hx ne).trans (omitted hy out).symm

theorem PairedMark.unique (hi : AffineIndependent ℝ v)
    (s : Facet (Tet v) S) (t : Facet (Tet v) T)
    {x : Mark S} {y z : Mark T} (a : PairedMark x y) (b : PairedMark x z) : y = z := by
  by_cases hit : x.val ∈ T
  · exact Subtype.ext ((a.fixed hit).symm.trans (b.fixed hit))
  have vert (u : Mark T) : u.val ∈ range v :=
    extremePoints_convexHull_subset (t.1.2.2.2.extremePoints_subset_extremePoints u.property)
  have miss (u : Mark T) (p : PairedMark x u) : u.val ∉ S :=
    (p.resolve_left (fun e => hit (e.symm ▸ u.property.1))).2
  exact Subtype.ext (outside_corner hi s (vert y) (miss y a) _ (vert z) (miss z b))

/-- Both faces are geometric subsets of space. In particular the
    correspondence is independent of any ordering of their vertices. -/
theorem facet_transport (hi : AffineIndependent ℝ v)
    (s : Facet (Tet v) S) (t : Facet (Tet v) T) :
    ∃ e : Mark S ≃ Mark T, ∀ x, PairedMark x (e x) := by
  classical
  obtain ⟨i,rfl,_⟩ := (tet_facet_iff hi S).mp s
  obtain ⟨j,rfl,_⟩ := (tet_facet_iff hi T).mp t
  let e := Equiv.swap (v i) (v j)
  have respect (x : X) :
      x ∈ (opposite v i).extremePoints ℝ ↔ e x ∈ (opposite v j).extremePoints ℝ := by
    rw [opposite_marks hi,opposite_marks hi]
    have in_range : x ∈ range v ↔ e x ∈ range v := by
      by_cases a : x = v i
      · rw [a,show e (v i) = v j from Equiv.swap_apply_left _ _]
        exact iff_of_true (mem_range_self _) (mem_range_self _)
      by_cases b : x = v j
      · rw [b,show e (v j) = v i from Equiv.swap_apply_right _ _]
        exact iff_of_true (mem_range_self _) (mem_range_self _)
      rw [show e x = x from Equiv.swap_apply_of_ne_of_ne a b]
    have eq : e x = v j ↔ x = v i := by
      rw [← show e (v i) = v j from Equiv.swap_apply_left _ _,e.injective.eq_iff]
    simp only [mem_diff,mem_singleton_iff,in_range,eq]
  refine ⟨e.subtypeEquiv respect,?_⟩
  intro x
  change x.val = e x.val ∨ (x.val ∉ opposite v j ∧ e x.val ∉ opposite v i)
  have miss (k : Fin 4) : v k ∉ opposite v k :=
    fun h => (opposite_vertex hi _ _).mp h rfl
  by_cases b : x.val = v j
  · rw [b,show e (v j) = v i from Equiv.swap_apply_right _ _]
    exact Or.inr ⟨miss j,miss i⟩
  have a : x.val ≠ v i := fun h => miss i (h ▸ x.property.1)
  exact Or.inl (Equiv.swap_apply_of_ne_of_ne a b).symm

#print axioms Mark
#print axioms PairedMark
#print axioms PairedMark.symm
#print axioms PairedMark.fixed
#print axioms opposite_marks
#print axioms facet_mark_count
#print axioms PairedMark.unique
#print axioms facet_transport

end PolyHex.Prescribed
