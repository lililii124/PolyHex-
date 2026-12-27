import CompatibleRefinement
import DiagonalCenter
import EdgeLink
import StarLink

/-!
# The full edge beneath a prescribed diagonal

In a compatible mesh every tetrahedron meeting an open diagonal
contains both endpoints as actual vertices. Its two missing faces
are identified by the endpoint slots. An existing cone with an
interior apex over a different boundary triangle cannot be touched
by a later diagonal midpoint.
-/
namespace PolyHex.Prescribed.Compatible
open Cubical Set
open scoped Classical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Compatible Q diag T) (f : Fin F) (i : Fin T)

theorem diagonal_subset_of_open {z : X}
    (hz : z ∈ openSegment ℝ ((Q.quad f).v (Grid.diagStart (diag f)))
      ((Q.quad f).v (Grid.diagStart (diag f)+2))) (hi : z ∈ Tet (t.vertices i)) :
    baseDiagonal (Q.quad f) (diag f) ⊆ Tet (t.vertices i) := by
  have sub := (Q.diag_extreme diag f (f,false) rfl).1
  have hit := (t.trace_other i (f,false)).2 (sub (left_mem_segment ℝ _ _))
    (sub (right_mem_segment ℝ _ _)) ⟨sub (openSegment_subset_segment ℝ _ _ hz),hi⟩ hz
  exact (convex_convexHull ℝ _).segment_subset hit.1.2 hit.2.2

theorem diagonal_subset (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    baseDiagonal (Q.quad f) (diag f) ⊆ Tet (t.vertices i) :=
  t.diagonal_subset_of_open f i (Q.diag_open diag f) hi

theorem diagonal_edge (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    IsExtreme ℝ (Tet (t.vertices i)) (baseDiagonal (Q.quad f) (diag f)) := by
  have h : IsExtreme ℝ (Tet (t.vertices i))
      (Tet (t.vertices i) ∩ baseDiagonal (Q.quad f) (diag f)) :=
    t.toRefined.diagonal_trace i f
  rw [inter_eq_self_of_subset_right (t.diagonal_subset f i hi)] at h
  exact h

theorem diagonal_vertices (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    ∃ a b, a ≠ b ∧ t.vertices i a = (Q.quad f).v (Grid.diagStart (diag f)) ∧
      t.vertices i b = (Q.quad f).v (Grid.diagStart (diag f)+2) := by
  have sub := t.diagonal_subset f i hi
  obtain ⟨a,ha⟩ := t.toRefined.corner_in_tet f (Grid.diagStart (diag f)) i
    (sub (left_mem_segment _ _ _))
  obtain ⟨b,hb⟩ := t.toRefined.corner_in_tet f (Grid.diagStart (diag f)+2) i
    (sub (right_mem_segment _ _ _))
  refine ⟨a,b,?_,ha,hb⟩
  rintro rfl
  exact (by decide : ∀ k : Fin 4, k ≠ k+2) _ ((Q.quad f).inj (ha.symm.trans hb))

theorem diagonal_misses (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) (a : Fin 4) :
    Q.diagPoint diag f ∉ opposite (t.vertices i) a ↔
      t.vertices i a = (Q.quad f).v (Grid.diagStart (diag f)) ∨
      t.vertices i a = (Q.quad f).v (Grid.diagStart (diag f)+2) := by
  obtain ⟨p,q,_,hp,hq⟩ := t.diagonal_vertices f i hi
  exact edge_misses (t.independent i) p q hp hq (Q.diag_open diag f) a

theorem diagonal_count (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    (Finset.univ.filter (fun a => Q.diagPoint diag f ∉ opposite (t.vertices i) a)).card = 2 := by
  obtain ⟨p,q,ne,hp,hq⟩ := t.diagonal_vertices f i hi
  exact edge_count (t.independent i) p q ne hp hq (Q.diag_open diag f)

theorem diagonal_fresh (a : Fin 4) : t.vertices i a ≠ Q.diagPoint diag f := by
  intro eq
  have fr := Q.diag_frontier diag f
  rw [← eq] at fr
  rcases t.toRefined.original_or_extra i a fr with ⟨g,k,h⟩ | extra
  · exact Q.diag_fresh diag f g k (h.trans eq)
  · rw [t.empty_extra] at extra
    exact extra.elim

theorem diagonal_on_base {a : Fin 4} (inside : t.vertices i a ∈ interior K)
    (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    Q.diagPoint diag f ∈ opposite (t.vertices i) a := by
  by_contra miss
  have interior_free (k : Fin 4) (eq : t.vertices i a = (Q.quad f).v k) : False := by
    have bd : t.vertices i a ∈ frontier K :=
      (Q.skin _).mpr ⟨f,eq.symm ▸ ((Q.quad f).corners k).1⟩
    exact bd.2 inside
  exact ((t.diagonal_misses f i hi a).mp miss).elim (interior_free _) (interior_free _)

theorem diagonal_cone_iff (j : Fin F × Bool) (facet : Facet (Tet (t.vertices i)) (Q.triangle diag j))
    (inside : ∃ a, t.vertices i a ∈ interior K) :
    Q.diagPoint diag f ∈ Tet (t.vertices i) ↔ j.1 = f := by
  refine ⟨?_,fun he => facet.1.2.2.2.1 ((Q.diag_through diag f j).mpr he)⟩
  intro hi
  obtain ⟨a,ha⟩ := inside
  obtain ⟨b,hb,_⟩ := (tet_facet_iff (t.independent i) _).mp facet
  have ab : a = b := by
    by_contra ne
    have hit := (opposite_vertex (t.independent i) a b).mpr ne
    have skin := (Q.triangle_skin diag _).mpr ⟨j,hb.subset hit⟩
    exact skin.2 ha
  apply (Q.diag_through diag f j).mp
  rw [← hb,← ab]
  exact t.diagonal_on_base f i ha hi

theorem triangles_inside (b : Bool) :
    Q.triangle diag (f,b) ⊆ t.toRefined.star (Q.diagPoint diag f) := by
  obtain ⟨j,hj⟩ := t.triangle_facet (f,b)
  have sub := hj.1.2.2.2.1
  exact fun _ hx => ⟨j,sub ((Q.diag_through diag f (f,b)).mpr rfl),sub hx⟩

theorem quad_inside : (Q.quad f).body ⊆ t.toRefined.star (Q.diagPoint diag f) := by
  rw [← halfQuad_union _ (diag f)]
  exact union_subset (t.triangles_inside f false) (t.triangles_inside f true)

theorem diagonal_corner (a : Fin 4) :
    t.vertices i a ∈ baseDiagonal (Q.quad f) (diag f) ↔
      t.vertices i a = (Q.quad f).v (Grid.diagStart (diag f)) ∨
      t.vertices i a = (Q.quad f).v (Grid.diagStart (diag f)+2) := by
  constructor
  · intro hit
    have one := (Q.diag_extreme diag f (f,false) rfl).1 hit
    obtain ⟨k,hk⟩ := t.vertex_on_triangle i a (f,false) one
    obtain ⟨l,hl⟩ := half_corner (Q.quad f) (diag f) false k
    have ex : t.vertices i a ∈ (Q.quad f).body.extremePoints ℝ := by
      rw [← hk,← hl]
      exact (Q.quad f).corners l
    have sub : baseDiagonal (Q.quad f) (diag f) ⊆ (Q.quad f).body :=
      (Q.diag_extreme diag f (f,false) rfl).1.trans (halfQuad_subset _ _ _)
    have e := inter_extremePoints_subset_extremePoints_of_subset sub ⟨hit,ex⟩
    have ends := (mem_extremePoints_iff_forall_segment.mp e).2
      _ (left_mem_segment _ _ _) _ (right_mem_segment _ _ _) hit
    exact ends.imp Eq.symm Eq.symm
  · rintro (h|h)
    · rw [h]; exact left_mem_segment _ _ _
    · rw [h]; exact right_mem_segment _ _ _

#print axioms triangles_inside
#print axioms quad_inside
#print axioms diagonal_corner
#print axioms diagonal_subset_of_open
#print axioms diagonal_subset
#print axioms diagonal_edge
#print axioms diagonal_vertices
#print axioms diagonal_misses
#print axioms diagonal_count
#print axioms diagonal_fresh
#print axioms diagonal_on_base
#print axioms diagonal_cone_iff

end PolyHex.Prescribed.Compatible
