import CleanGrid
import RecoverFacets
import PatchContact

/-!
# Compatible grids and clean refinements

A prescribed boundary facet is a face of some tetrahedron. Its contacts
with every tetrahedron are therefore faces on both sides. This supplies
the refinement structure, and extremality then excludes extra vertices.
Both conversions preserve the indexed list of tetrahedra.
-/
namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

namespace Compatible
variable (t : Compatible Q diag T)

theorem triangle_facet (j : Fin F × Bool) :
    ∃ i, Facet (Tet (t.vertices i)) (Q.triangle diag j) :=
  ((t.skin _).mpr ⟨j.1,j.2,rfl⟩).1

theorem triangle_contacts (i : Fin T) (j : Fin F × Bool) :
    IsExtreme ℝ (Tet (t.vertices i)) (Tet (t.vertices i) ∩ Q.triangle diag j) ∧
    IsExtreme ℝ (Q.triangle diag j) (Q.triangle diag j ∩ Tet (t.vertices i)) := by
  obtain ⟨k,hk⟩ := t.triangle_facet j
  obtain ⟨a,b⟩ := patch_restrict hk.1.2.2.2 (t.contact k i) (t.contact i k)
  exact ⟨by rw [inter_comm]; exact b,a⟩

theorem trace (i : Fin T) (j : Fin F × Bool) :
    IsExtreme ℝ (Tet (t.vertices i)) (Tet (t.vertices i) ∩ Q.triangle diag j) :=
  (t.triangle_contacts i j).1

theorem trace_other (i : Fin T) (j : Fin F × Bool) :
    IsExtreme ℝ (Q.triangle diag j) (Q.triangle diag j ∩ Tet (t.vertices i)) :=
  (t.triangle_contacts i j).2

theorem on_boundary {x : X} (hit : x ∈ frontier K) (i : Fin T) (hi : x ∈ Tet (t.vertices i)) :
    ∃ j, x ∈ Q.triangle diag j ∧
      IsExtreme ℝ (Q.triangle diag j) (Q.triangle diag j ∩ Tet (t.vertices i)) := by
  obtain ⟨j,hj⟩ := (Q.triangle_skin diag x).mp hit
  exact ⟨j,(t.trace_other i j).1 ⟨hj,hi⟩,t.trace_other i j⟩

def toRefined : Refined Q diag T where
  vertices := t.vertices
  independent := t.independent
  nodup := t.nodup
  cover := t.cover
  contact := t.contact
  trace := t.trace

theorem vertex_on_triangle (i : Fin T) (a : Fin 4) (j : Fin F × Bool)
    (hit : t.vertices i a ∈ Q.triangle diag j) :
    t.vertices i a ∈ range (halfTriple (Q.quad j.1) (diag j.1) j.2) := by
  have extreme : t.vertices i a ∈ (Tet (t.vertices i)).extremePoints ℝ := by
    rw [Tet,FlagContact.simplex_vertices (t.independent i)]
    exact mem_range_self _
  have vertex := (t.trace_other i j).extremePoints_subset_extremePoints
    (inter_extremePoints_subset_extremePoints_of_subset inter_subset_right
      ⟨⟨hit,extreme.1⟩,extreme⟩)
  rw [Grid.triangle,← half_hull] at vertex
  exact extremePoints_convexHull_subset vertex

theorem clean : t.toRefined.Clean := t.vertex_on_triangle

theorem empty_extra : t.toRefined.Extra = ∅ := t.toRefined.empty_of_clean t.clean

theorem rational_iff : t.toRefined.Rational ↔ t.Rational := Iff.rfl

theorem compatible_toRefined (d : Domain K) :
    t.toRefined.compatible d t.clean = t := rfl

end Compatible

theorem Refined.toRefined_compatible (t : Refined Q diag T) (d : Domain K)
    (clean : t.Clean) : (t.compatible d clean).toRefined = t := rfl

/-- An equivalence at the same fixed diagonal choices and tetrahedron count. -/
def compatibleEquiv (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) (T : ℕ) :
    Compatible Q diag T ≃ {r : Refined Q diag T // r.Extra = ∅} where
  toFun t := ⟨t.toRefined,t.empty_extra⟩
  invFun r := r.val.compatible d (r.val.clean_of_empty r.property)
  left_inv t := t.compatible_toRefined d
  right_inv r := Subtype.ext (r.val.toRefined_compatible d _)

#print axioms Compatible.triangle_facet
#print axioms Compatible.triangle_contacts
#print axioms Compatible.trace
#print axioms Compatible.trace_other
#print axioms Compatible.on_boundary
#print axioms Compatible.toRefined
#print axioms Compatible.vertex_on_triangle
#print axioms Compatible.clean
#print axioms Compatible.empty_extra
#print axioms Compatible.rational_iff
#print axioms Compatible.compatible_toRefined
#print axioms Refined.toRefined_compatible
#print axioms compatibleEquiv

end PolyHex.Prescribed
