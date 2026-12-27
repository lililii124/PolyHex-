import Refinement
import SelectedEdges
import Center

/-!
# The prescribed vertices and edges in a boundary refinement

Extremality passes between incident quadrilaterals and then from a boundary
triangle to every tetrahedron meeting it at the specified vertex. Edges may
be subdivided in a refinement, but no tetrahedron edge can cross one.
-/

namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem half_corner (g : Quad) (d b : Bool) (k : Fin 3) :
    halfTriple g d b k ∈ range g.v := by
  unfold halfTriple
  fin_cases k <;> exact Set.mem_range_self _

namespace Grid
variable (Q : Grid K F q)

theorem corner_transfer (f : Fin F) (k : Fin 4) {g : Fin F}
    (h : (Q.quad f).v k ∈ (Q.quad g).body) :
    (Q.quad f).v k ∈ (Q.quad g).body.extremePoints ℝ := by
  have ht := Q.meet g f
  apply ht.extremePoints_subset_extremePoints
  have e := (Q.quad f).corners k
  exact inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_right
    ⟨⟨h,e.1⟩,e⟩

theorem corner_in_triangle (diag : Fin F → Bool) (f : Fin F) (k : Fin 4)
    (j : Fin F × Bool) (h : (Q.quad f).v k ∈ Q.triangle diag j) :
    (Q.quad f).v k ∈ range (halfTriple (Q.quad j.1) (diag j.1) j.2) := by
  have sub : Q.triangle diag j ⊆ (Q.quad j.1).body := halfQuad_subset _ _ _
  have e := Q.corner_transfer f k (sub h)
  have r := inter_extremePoints_subset_extremePoints_of_subset sub ⟨h,e⟩
  rw [Grid.triangle, ← half_hull] at r
  exact extremePoints_convexHull_subset r

theorem corner_on_edge (f : Fin F) (k : Fin 4) (j : Fin q)
    (h : (Q.quad f).v k ∈ Q.edge j) : (Q.quad f).v k ∈ Q.edgeEnds j := by
  obtain ⟨g,_,ex⟩ := Q.side j
  have pt := Q.corner_transfer f k (ex.1 h)
  have vertex := inter_extremePoints_subset_extremePoints_of_subset ex.1 ⟨h,pt⟩
  rw [← convexHull_pair] at vertex
  exact extremePoints_convexHull_subset vertex

end Grid

namespace Refined
variable (t : Refined Q diag T)

theorem original_or_extra (i : Fin T) (a : Fin 4) (skin : t.vertices i a ∈ frontier K) :
    (∃ f k, (Q.quad f).v k = t.vertices i a) ∨ t.vertices i a ∈ t.Extra := by
  by_cases h : ∃ f k, (Q.quad f).v k = t.vertices i a
  · exact Or.inl h
  · exact Or.inr ⟨i,a,rfl,skin,fun f k eq => h ⟨f,k,eq⟩⟩

theorem clean_of_empty (h : t.Extra = ∅) : t.Clean := by
  intro i a j hit
  have skin := (Q.triangle_skin diag _).mpr ⟨j,hit⟩
  rcases t.original_or_extra i a skin with ⟨f,k,eq⟩ | extra
  · rw [← eq] at hit ⊢
    exact Q.corner_in_triangle diag f k j hit
  · rw [h] at extra
    exact extra.elim

theorem empty_of_clean (h : t.Clean) : t.Extra = ∅ := by
  refine Set.Subset.antisymm ?_ (Set.empty_subset _)
  rintro _ ⟨i,a,rfl,skin,fresh⟩
  obtain ⟨j,hit⟩ := (Q.triangle_skin diag _).mp skin
  obtain ⟨k,eq⟩ := h i a j hit
  obtain ⟨m,hm⟩ := half_corner (Q.quad j.1) (diag j.1) j.2 k
  exact fresh j.1 m (hm.trans eq)

theorem clean_iff_empty : t.Clean ↔ t.Extra = ∅ := ⟨t.empty_of_clean,t.clean_of_empty⟩

include t in
theorem closed : IsClosed K := by
  have union : K = ⋃ i, Tet (t.vertices i) := by
    ext x
    rw [Set.mem_iUnion]
    exact t.cover x
  rw [union]
  exact isClosed_iUnion_of_finite (fun i => (Set.finite_range (t.vertices i)).isClosed_convexHull)

theorem corner_in_tet (f : Fin F) (k : Fin 4) (i : Fin T)
    (h : (Q.quad f).v k ∈ Tet (t.vertices i)) :
    (Q.quad f).v k ∈ range (t.vertices i) := by
  have v := (Q.quad f).corners k
  have point : (Q.quad f).v k ∈ (Q.quad f).body := v.1
  rw [← halfQuad_union _ (diag f)] at point
  have key (b : Bool) (hb : (Q.quad f).v k ∈ Q.triangle diag (f,b)) :
      (Q.quad f).v k ∈ range (t.vertices i) := by
    have sub : Tet (t.vertices i) ∩ Q.triangle diag (f,b) ⊆ (Q.quad f).body :=
      Set.inter_subset_right.trans (halfQuad_subset _ _ _)
    have extreme := inter_extremePoints_subset_extremePoints_of_subset sub ⟨⟨h,hb⟩,v⟩
    exact extremePoints_convexHull_subset
      ((t.trace i (f,b)).extremePoints_subset_extremePoints extreme)
  exact point.elim (key false) (key true)

theorem corner_present (f : Fin F) (k : Fin 4) :
    ∃ i a, t.vertices i a = (Q.quad f).v k := by
  have skin := (Q.skin _).mpr ⟨f,((Q.quad f).corners k).1⟩
  obtain ⟨i,hi⟩ := (t.cover _).mp (t.closed.frontier_subset skin)
  exact ⟨i,t.corner_in_tet f k i hi⟩

theorem edge_trace (i : Fin T) (j : Fin q) :
    IsExtreme ℝ (Tet (t.vertices i)) (Tet (t.vertices i) ∩ Q.edge j) := by
  obtain ⟨f,_,ex⟩ := Q.side j
  refine ⟨Set.inter_subset_left, ?_⟩
  intro x hx y hy z hz seg
  have point := ex.1 hz.2
  rw [← halfQuad_union _ (diag f)] at point
  have both (b : Bool) (hb : z ∈ Q.triangle diag (f,b)) : x ∈ Q.edge j ∧ y ∈ Q.edge j := by
    obtain ⟨cx,cy⟩ := (t.trace i (f,b)).2 hx hy ⟨hz.1,hb⟩ seg
    exact ex.2 (halfQuad_subset _ _ _ cx.2) (halfQuad_subset _ _ _ cy.2) hz.2 seg
  obtain ⟨a,b⟩ := point.elim (both false) (both true)
  exact ⟨⟨hx,a⟩,⟨hy,b⟩⟩

theorem edge_no_cross (i : Fin T) (j : Fin q) {x y z : X}
    (hx : x ∈ Tet (t.vertices i)) (hy : y ∈ Tet (t.vertices i))
    (seg : z ∈ openSegment ℝ x y) (hit : z ∈ Q.edge j) :
    x ∈ Q.edge j ∧ y ∈ Q.edge j := by
  have hz : z ∈ Tet (t.vertices i) :=
    (convex_convexHull ℝ _).openSegment_subset hx hy seg
  obtain ⟨xj,yj⟩ := (t.edge_trace i j).2 hx hy ⟨hz,hit⟩ seg
  exact ⟨xj.2,yj.2⟩

theorem diagonal_trace (i : Fin T) (f : Fin F) :
    IsExtreme ℝ (Tet (t.vertices i))
      (Tet (t.vertices i) ∩ baseDiagonal (Q.quad f) (diag f)) := by
  have h := (t.trace i (f,false)).inter (t.trace i (f,true))
  have eq : Q.triangle diag (f,false) ∩ Q.triangle diag (f,true) =
      baseDiagonal (Q.quad f) (diag f) := halfQuad_inter _ _ false
  rw [← Set.inter_inter_distrib_left, eq] at h
  exact h

theorem edge_vertex (j : Fin q) (free : Disjoint t.Extra (Q.edge j))
    {i : Fin T} {a : Fin 4} (hit : t.vertices i a ∈ Q.edge j) :
    t.vertices i a ∈ Q.edgeEnds j := by
  obtain ⟨f,_,ex⟩ := Q.side j
  have skin := (Q.skin _).mpr ⟨f,ex.1 hit⟩
  rcases t.original_or_extra i a skin with ⟨g,k,eq⟩ | extra
  · rw [← eq] at hit ⊢
    exact Q.corner_on_edge g k j hit
  · exact (Set.disjoint_left.mp free extra hit).elim

private theorem end_forced {A : Set X} {p q z : X} (sub : A ⊆ {p,q})
    (inside : z ∈ convexHull ℝ A) (diff : z ≠ q) : p ∈ A := by
  by_contra hp
  have one : A ⊆ {q} := by
    intro x hx
    have h : x = p ∨ x = q := sub hx
    exact h.resolve_left (fun eq => hp (eq ▸ hx))
  have h := convexHull_mono one inside
  rw [convexHull_singleton] at h
  exact diff h

/-- If the prescribed edge contains no extra vertices, a tetrahedron
    touching its open segment must have both endpoints among its vertices. -/
theorem edge_full (i : Fin T) (j : Fin q) (free : Disjoint t.Extra (Q.edge j))
    {z : X} (hz : z ∈ Tet (t.vertices i))
    (openHit : z ∈ openSegment ℝ (Q.edges j).1 (Q.edges j).2) :
    (Q.edges j).1 ∈ range (t.vertices i) ∧ (Q.edges j).2 ∈ range (t.vertices i) := by
  have hit : z ∈ Q.edge j := openSegment_subset_segment ℝ _ _ openHit
  let A := range (t.vertices i) ∩ (Tet (t.vertices i) ∩ Q.edge j)
  have sub : A ⊆ {(Q.edges j).1, (Q.edges j).2} := by
    rintro _ ⟨⟨k,rfl⟩,_,h⟩
    exact t.edge_vertex j free h
  have rev := sub
  rw [Set.pair_comm] at rev
  have cv : Convex ℝ (Tet (t.vertices i) ∩ Q.edge j) :=
    (convex_convexHull ℝ _).inter (convex_segment _ _)
  have inside : z ∈ convexHull ℝ A := by
    rw [← PyramidFaces.generated_by_vertices cv (t.edge_trace i j)]
    exact ⟨hz,hit⟩
  obtain ⟨_,ne,_⟩ := Q.side j
  have left : z ≠ (Q.edges j).1 := by
    rintro rfl
    exact ne.symm ((segment_endpoint _ _).2
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) openHit).2
  have right : z ≠ (Q.edges j).2 := by
    rintro rfl
    rw [openSegment_symm] at openHit
    exact ne ((segment_endpoint _ _).2
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _) openHit).2
  exact ⟨(end_forced sub inside right).1,(end_forced rev inside left).1⟩

theorem edge_realized (j : Fin q) (free : Disjoint t.Extra (Q.edge j)) :
    ∃ i a b, t.vertices i a = (Q.edges j).1 ∧ t.vertices i b = (Q.edges j).2 := by
  let p := (Q.edges j).1
  let r := (Q.edges j).2
  let z := (1/2 : ℝ) • p + (1/2 : ℝ) • r
  have op : z ∈ openSegment ℝ p r := ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
  obtain ⟨f,_,ex⟩ := Q.side j
  have skin := (Q.skin z).mpr ⟨f,ex.1 (openSegment_subset_segment ℝ _ _ op)⟩
  obtain ⟨i,hi⟩ := (t.cover z).mp (t.closed.frontier_subset skin)
  obtain ⟨⟨a,left⟩,⟨b,right⟩⟩ := t.edge_full i j free hi op
  exact ⟨i,a,b,left,right⟩

#print axioms Grid.corner_transfer
#print axioms Grid.corner_in_triangle
#print axioms clean_of_empty
#print axioms empty_of_clean
#print axioms corner_in_tet
#print axioms corner_present
#print axioms edge_trace
#print axioms edge_no_cross
#print axioms diagonal_trace
#print axioms edge_vertex
#print axioms edge_full
#print axioms edge_realized

end Refined
end PolyHex.Prescribed
