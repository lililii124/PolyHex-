import StarSurface
import PatchContact
import ConeGrid

/-!
# Geometric triangles of the link and the original boundary fan

Deleting one corner of a tetrahedron gives a triangle of the link. Its
contacts are inherited from the tetrahedralization. Each portion of the
original surface through the deleted vertex is the union of cones over
the traces of these triangles, including singletons and empty traces.
-/

namespace PolyHex.Prescribed.Refined
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T) {v : X}

/-- The actual three remaining points, in the order of their original slots. -/
def linkTri (i : Fin T) (a : Fin 4) : Fin 3 → X :=
  fun b => t.vertices i (a.succAbove b)

theorem link_hull (i : Fin T) (a : Fin 4) :
    Tri (t.linkTri i a) = opposite (t.vertices i) a := by
  change convexHull ℝ (range (t.vertices i ∘ a.succAbove)) = _
  rw [range_comp,Fin.range_succAbove,compl_eq_univ_diff,opposite]

theorem link_independent (i : Fin T) (a : Fin 4) :
    AffineIndependent ℝ (t.linkTri i a) :=
  (t.independent i).comp_embedding (⟨a.succAbove,Fin.succAbove_right_injective⟩ : Fin 3 ↪ Fin 4)

theorem link_old (i : Fin T) (a : Fin 4) (b : Fin 3) :
    (∃ k c, t.vertices k c = t.linkTri i a b) ∧ t.linkTri i a b ≠ t.vertices i a :=
  ⟨⟨i,a.succAbove b,rfl⟩,fun eq => a.succAbove_ne b ((t.independent i).injective eq)⟩

private theorem restrict_trace {A E R : Set X} (ex : IsExtreme ℝ A E)
    (h : IsExtreme ℝ A (A ∩ R)) : IsExtreme ℝ E (E ∩ R) := by
  have both := ex.inter h
  rw [← inter_assoc,inter_eq_self_of_subset_left ex.1] at both
  exact both.mono ex.1 inter_subset_left

theorem link_meet (i : Fin T) (a : Fin 4) (j : Fin T) (b : Fin 4) :
    IsExtreme ℝ (opposite (t.vertices i) a)
      (opposite (t.vertices i) a ∩ opposite (t.vertices j) b) := by
  have h := (patch_restrict (t.link_facet j b).1.2.2.2 (t.contact j i) (t.contact i j)).2
  rw [inter_comm] at h
  exact restrict_trace (t.link_facet i a).1.2.2.2 h

theorem link_trace (i : Fin T) (a : Fin 4) (k : Fin F × Bool) :
    IsExtreme ℝ (opposite (t.vertices i) a)
      (opposite (t.vertices i) a ∩ Q.triangle diag k) :=
  restrict_trace (t.link_facet i a).1.2.2.2 (t.trace i k)

/-- The trace of a single incident tetrahedron on a prescribed triangle
    through its apex is determined by its base trace and the apex alone. -/
theorem fan_piece (i : Fin T) (a : Fin 4) (k : Fin F × Bool)
    (hk : t.vertices i a ∈ Q.triangle diag k) :
    Tet (t.vertices i) ∩ Q.triangle diag k =
      convexHull ℝ (insert (t.vertices i a) (opposite (t.vertices i) a ∩ Q.triangle diag k)) := by
  have cv : Convex ℝ (Tet (t.vertices i) ∩ Q.triangle diag k) :=
    (convex_convexHull ℝ _).inter (halfQuad_convex _ _ _)
  refine Subset.antisymm ?_ (convexHull_min (insert_subset_iff.mpr ⟨?_,?_⟩) cv)
  · rw [PyramidFaces.generated_by_vertices cv (t.trace i k)]
    apply convexHull_mono
    rintro _ ⟨⟨b,rfl⟩,_,hb⟩
    by_cases eq : b = a
    · exact mem_insert_iff.mpr (.inl (congrArg _ eq))
    · exact mem_insert_iff.mpr (.inr ⟨(opposite_vertex (t.independent i) b a).mpr eq,hb⟩)
  · exact ⟨subset_convexHull ℝ _ (mem_range_self a),hk⟩
  · exact inter_subset_inter (t.link_facet i a).1.2.2.2.1 Subset.rfl

/-- The fan is formed from all incident tetrahedra. An empty base trace
    still contributes the apex because the convex hull uses insert. -/
theorem fan_cone (hv : v ∈ t.Extra) (k : Fin F × Bool) (hk : v ∈ Q.triangle diag k)
    (x : X) : x ∈ t.star v ∩ Q.triangle diag k ↔
      ∃ i a, t.vertices i a = v ∧
        x ∈ convexHull ℝ (insert v (opposite (t.vertices i) a ∩ Q.triangle diag k)) := by
  constructor
  · rintro ⟨⟨i,hi,xi⟩,xk⟩
    obtain ⟨a,apex⟩ := t.vertex_transfer hv i hi
    have eq := t.fan_piece i a k (apex.symm ▸ hk)
    rw [apex] at eq
    exact ⟨i,a,apex,eq ▸ (show x ∈ Tet (t.vertices i) ∩ Q.triangle diag k from ⟨xi,xk⟩)⟩
  · rintro ⟨i,a,apex,hx⟩
    have eq := t.fan_piece i a k (apex.symm ▸ hk)
    rw [apex] at eq
    rw [← eq] at hx
    exact ⟨⟨i,subset_convexHull ℝ _ ⟨a,apex⟩,hx.1⟩,hx.2⟩

#print axioms link_hull
#print axioms link_independent
#print axioms link_old
#print axioms link_meet
#print axioms link_trace
#print axioms fan_piece
#print axioms fan_cone

end PolyHex.Prescribed.Refined
