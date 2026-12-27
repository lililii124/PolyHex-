import InsertMeet
import CompatibleRefinement
import DiagonalCenter
import StarLink

/-!
# Inserting a point in a tetrahedralization

The list of children is preserved with its actual vertex orderings.
Equality of two child bodies forces equality of their parents by
maximality of each retained facet. The closed star as a subset of
space is unchanged, including when the point is on a shared edge.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {w r u p : Fin 4 → X} {v : X}

theorem finite_children (w : Fin 4 → X) (v : X) : (children w v).Finite := by
  refine ((finite_range (insertTet w v)).insert w).subset ?_
  rintro u (⟨_,rfl⟩|⟨_,a,_,rfl⟩)
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_range_self a)

/-- Among the faces of a parent, only the entire parent contains a child. -/
theorem child_spans (hw : AffineIndependent ℝ w) (hu : u ∈ children w v)
    {A : Set X} (cv : Convex ℝ A) (ex : IsExtreme ℝ (Tet w) A)
    (inside : Tet u ⊆ A) : Tet w ⊆ A := by
  rcases hu with ⟨_,rfl⟩|⟨hv,a,miss,rfl⟩
  · exact inside
  rw [insertTet_hull] at inside
  have apex := inside (subset_convexHull ℝ _ (mem_insert v (opposite w a)))
  by_contra ne
  have proper : ProperFace (Tet w) A := ⟨⟨v,apex⟩,fun e => ne e.ge,cv,ex⟩
  have sub : opposite w a ⊆ A :=
    (subset_insert _ _).trans ((subset_convexHull ℝ _).trans inside)
  exact miss (((opposite_facet hw a).2 A proper sub).symm.subset apex)

theorem child_nodup (hw : AffineIndependent ℝ w) (hr : AffineIndependent ℝ r)
    (wr : IsExtreme ℝ (Tet w) (Tet w ∩ Tet r))
    (rw' : IsExtreme ℝ (Tet r) (Tet r ∩ Tet w))
    (hu : u ∈ children w v) (hp : p ∈ children r v) (e : Tet u = Tet p) :
    Tet w = Tet r := by
  have cw : Convex ℝ (Tet w) := convex_convexHull ℝ _
  have cr : Convex ℝ (Tet r) := convex_convexHull ℝ _
  have left := child_spans hw hu (cw.inter cr) wr
    (subset_inter (child_sub hu) (e.subset.trans (child_sub hp)))
  have right := child_spans hr hp (cr.inter cw) rw'
    (subset_inter (child_sub hp) (e.symm.subset.trans (child_sub hu)))
  exact Subset.antisymm (left.trans inter_subset_right) (right.trans inter_subset_right)

theorem child_order (hw : AffineIndependent ℝ w)
    (hu : u ∈ children w v) (hp : p ∈ children w v) (e : Tet u = Tet p) : u = p := by
  rcases hu with ⟨miss,rfl⟩|⟨hv,a,ha,rfl⟩ <;>
    rcases hp with ⟨out,rfl⟩|⟨inside,b,hb,rfl⟩
  · rfl
  · exact (miss inside).elim
  · exact (out hv).elim
  · exact congrArg (insertTet w v) (insertTet_inj hw hv a b ha hb e)

theorem child_vertex (hu : u ∈ children w v) (a) : u a = v ∨ ∃ b, w b = u a := by
  rcases hu with ⟨_,rfl⟩|⟨_,i,_,rfl⟩
  · exact Or.inr ⟨a,rfl⟩
  · refine Fin.cases (Or.inl rfl) ?_ a
    exact fun k => Or.inr ⟨i.succAbove k,rfl⟩

theorem child_center (hu : u ∈ children w v) (hv : v ∈ Tet w) : u 0 = v := by
  rcases hu with ⟨miss,_⟩|⟨_,_,_,rfl⟩
  · exact (miss hv).elim
  · rfl

#print axioms finite_children
#print axioms child_spans
#print axioms child_nodup
#print axioms child_order
#print axioms child_vertex
#print axioms child_center

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
namespace Refined
variable (t : Refined Q diag T)

def offspring (v : X) : Set (Fin 4 → X) := {u | ∃ i, u ∈ children (t.vertices i) v}

theorem finite_offspring (v : X) : (t.offspring v).Finite := by
  have eq : t.offspring v = ⋃ i, children (t.vertices i) v := by
    ext u
    rw [mem_iUnion]
    rfl
  rw [eq]
  exact finite_iUnion (fun i => finite_children (t.vertices i) v)

theorem offspring_nodup (hu : u ∈ t.offspring v) (hp : p ∈ t.offspring v)
    (e : Tet u = Tet p) : u = p := by
  obtain ⟨i,hi⟩ := hu
  obtain ⟨j,hj⟩ := hp
  have same := t.nodup (child_nodup (t.independent i) (t.independent j) (t.contact i j)
    (t.contact j i) hi hj e)
  subst j
  exact child_order (t.independent i) hi hj e

theorem enumerate_children (v : X) :
    ∃ U, ∃ s : Refined Q diag U, ∀ u, (∃ j, s.vertices j = u) ↔
      ∃ i, u ∈ children (t.vertices i) v := by
  let D := t.offspring v
  letI : Finite ↥D := (t.finite_offspring v).to_subtype
  obtain ⟨U,⟨e⟩⟩ := Finite.exists_equiv_fin ↥D
  let W : Fin U → Fin 4 → X := fun i => (e.symm i).val
  have mem (j) : W j ∈ t.offspring v := (e.symm j).property
  have all (u) : (∃ j, W j = u) ↔ ∃ i, u ∈ children (t.vertices i) v := by
    constructor
    · rintro ⟨j,rfl⟩
      exact mem j
    · intro h
      exact ⟨e ⟨u,h⟩,by simp [W]⟩
  refine ⟨U,⟨W,?_,?_,?_,?_,?_⟩,all⟩
  · intro j
    obtain ⟨i,hi⟩ := mem j
    exact child_independent (t.independent i) hi
  · intro j k h
    exact e.symm.injective (Subtype.ext (t.offspring_nodup (mem j) (mem k) h))
  · intro x
    rw [t.cover]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨u,hu,hit⟩ := (child_cover (t.independent i) v x).mp hi
      obtain ⟨j,rfl⟩ := (all u).mpr ⟨i,hu⟩
      exact ⟨j,hit⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,hi⟩ := mem j
      exact ⟨i,child_sub hi hj⟩
  · intro j k
    obtain ⟨i,hi⟩ := mem j
    obtain ⟨l,hl⟩ := mem k
    exact child_contact (t.independent i) (t.independent l) (t.contact i l) (t.contact l i) hi hl
  · intro j k
    obtain ⟨i,hi⟩ := mem j
    exact face_trace (t.trace i k) (child_sub hi)

#print axioms finite_offspring
#print axioms offspring_nodup
#print axioms enumerate_children

/-- For a point of the solid the inserted ordering always places the new
    vertex in slot zero of every incident child. -/
theorem insert_at (v : X) :
    ∃ U, ∃ s : Refined Q diag U, s.Extra ⊆ insert v t.Extra ∧
      (RationalPoint v → t.Rational → s.Rational) ∧ s.star v = t.star v ∧
      (∀ j, v ∈ Tet (s.vertices j) → s.vertices j 0 = v) ∧
      ∀ u, (∃ j, s.vertices j = u) ↔ ∃ i, u ∈ children (t.vertices i) v := by
  obtain ⟨U,s,all⟩ := t.enumerate_children v
  have parent (j) : ∃ i, s.vertices j ∈ children (t.vertices i) v :=
    (all _).mp ⟨j,rfl⟩
  refine ⟨U,s,?_,?_,?_,?_,all⟩
  · rintro _ ⟨j,a,rfl,front,fresh⟩
    obtain ⟨i,hi⟩ := parent j
    rcases child_vertex hi a with e | ⟨b,e⟩
    · exact Or.inl e
    · exact Or.inr ⟨i,b,e,front,fresh⟩
  · intro rv rt j a
    obtain ⟨i,hi⟩ := parent j
    rcases child_vertex hi a with e | ⟨b,e⟩
    · exact e.symm ▸ rv
    · exact e ▸ rt i b
  · ext x
    constructor
    · rintro ⟨j,hj,hx⟩
      obtain ⟨i,hi⟩ := parent j
      exact ⟨i,child_sub hi hj,child_sub hi hx⟩
    · rintro ⟨i,hi,hx⟩
      obtain ⟨u,hu,hit⟩ := (child_cover (t.independent i) v x).mp hx
      obtain ⟨j,rfl⟩ := (all u).mpr ⟨i,hu⟩
      exact ⟨j,subset_convexHull ℝ _ ⟨0,child_center hu hi⟩,hit⟩
  · intro j hj
    obtain ⟨i,hi⟩ := parent j
    exact child_center hi (child_sub hi hj)

#print axioms insert_at

end Refined

namespace Compatible
variable (t : Compatible Q diag T)

/-- The midpoint is the only additional boundary vertex. The star has the
    same support before and after bisection, including its whole frontier. -/
theorem insert_grid (f : Fin F) :
    ∃ U, ∃ r : Refined Q diag U, r.Extra = {Q.diagPoint diag f} ∧
      (Q.Rational → t.Rational → r.Rational) ∧
      r.star (Q.diagPoint diag f) = t.toRefined.star (Q.diagPoint diag f) ∧
      ∀ u, (∃ j, r.vertices j = u) ↔ ∃ i, u ∈ children (t.vertices i) (Q.diagPoint diag f) := by
  obtain ⟨U,r,exts,rat,star,center,all⟩ := t.toRefined.insert_at (Q.diagPoint diag f)
  refine ⟨U,r,Subset.antisymm ?_ ?_,fun rq => rat (Q.diag_rational diag f rq),star,all⟩
  · rw [t.empty_extra] at exts
    simpa using exts
  · have fr := Q.diag_frontier diag f
    obtain ⟨j,hj⟩ := (r.cover _).mp (r.closed.frontier_subset fr)
    exact singleton_subset_iff.mpr ⟨j,0,center j hj,fr,Q.diag_fresh diag f⟩

#print axioms insert_grid

end Compatible
end PolyHex.Prescribed
