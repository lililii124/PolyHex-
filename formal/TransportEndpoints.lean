import FacetTransport
import PeakSideFacets

/-!
# Endpoint constraints for a transported mark

The first and second admissible source corners cannot both be sent
to the forbidden target corner. This works for every total bijection
and therefore also for a composite through any number of tetrahedra.
-/
namespace PolyHex.Prescribed
open Set Cubical

variable {S T : Set X} {u w : Fin 3 → X}

theorem triangle_mark_count (hi : AffineIndependent ℝ u) :
    ((Tri u).extremePoints ℝ).ncard = 3 := by
  rw [Tri,FlagContact.simplex_vertices hi,← image_univ,ncard_image_of_injective _ hi.injective,
    ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin]

theorem transport_avoid (hi : AffineIndependent ℝ u) (src : Tri u = S)
    (e : Mark S ≃ Mark T) (z : X) :
    ∃ x : Mark S, (x.val = u 1 ∨ x.val = u 2) ∧ (e x).val ≠ z := by
  have mem (i : Fin 3) : u i ∈ S.extremePoints ℝ := by
    rw [← src,Tri,FlagContact.simplex_vertices hi]
    exact mem_range_self i
  let x : Mark S := ⟨u 1,mem 1⟩
  let y : Mark S := ⟨u 2,mem 2⟩
  by_cases hit : (e x).val = z
  · refine ⟨y,Or.inr rfl,?_⟩
    intro bad
    have eq := e.injective (Subtype.ext (hit.trans bad.symm))
    exact (by decide : (1 : Fin 3) ≠ 2) (hi.injective (congrArg Subtype.val eq))
  · exact ⟨x,Or.inl rfl,hit⟩

theorem triangle_endpoints (hu : AffineIndependent ℝ u) (hw : AffineIndependent ℝ w)
    (src : Tri u = S) (dst : Tri w = T) (e : Mark S ≃ Mark T) :
    ∃ x : Mark S, (x.val = u 1 ∨ x.val = u 2) ∧ ((e x).val = w 1 ∨ (e x).val = w 2) := by
  obtain ⟨x,hx,ne⟩ := transport_avoid hu src e (w 0)
  have vert : (e x).val ∈ T.extremePoints ℝ := (e x).property
  have corners : T.extremePoints ℝ = range w := by
    rw [← dst,Tri,FlagContact.simplex_vertices hw]
  obtain ⟨k,hk⟩ := corners.subset vert
  refine ⟨x,hx,?_⟩
  fin_cases k
  · exact (ne hk.symm).elim
  · exact Or.inl hk.symm
  · exact Or.inr hk.symm

private theorem end_mem {a b x : X} (h : x = a ∨ x = b) : x ∈ segment ℝ a b := by
  rcases h with rfl | rfl
  · exact left_mem_segment _ _ _
  · exact right_mem_segment _ _ _

namespace Peaks
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X}

theorem endpoints (p : Peaks r univ z) (f g : Fin F) (i j : Fin 4)
    (e : Mark (p.side f i) ≃ Mark (p.side g j)) :
    ∃ x, x.val ∈ Q.edge (Q.face_edge f i) ∧ (e x).val ∈ Q.edge (Q.face_edge g j) := by
  obtain ⟨x,hx,hy⟩ := triangle_endpoints
    (p.side_independent (mem_univ f) i) (p.side_independent (mem_univ g) j)
    (p.side_hull f i) (p.side_hull g j) e
  rw [Q.face_edge_eq,Q.face_edge_eq]
  exact ⟨x,end_mem hx,end_mem hy⟩

end Peaks

#print axioms triangle_mark_count
#print axioms transport_avoid
#print axioms triangle_endpoints
#print axioms Peaks.endpoints

end PolyHex.Prescribed
