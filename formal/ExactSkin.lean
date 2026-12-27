import Prescribed

/-!
# Exact boundary subcomplex

The facet table in an output indexes geometric sets. Here we recover the
vertices, edges and facets on the topological frontier directly from it.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q : ℕ} {Q : Grid K F q}

theorem Quad.convex (g : Quad) : Convex ℝ g.body := convex_convexHull ℝ _

theorem Quad.rigid {g h : Quad} (e : IsExtreme ℝ h.body g.body) : g.body = h.body := by
  have inH (i : Fin 4) : ∃ j, h.v j = g.v i :=
    show g.v i ∈ range h.v from
      extremePoints_convexHull_subset (e.extremePoints_subset_extremePoints (g.corners i))
  choose σ hs using inH
  have inj : Function.Injective σ := fun i j p =>
    g.inj ((hs i).symm.trans ((congrArg h.v p).trans (hs j)))
  have onto := Finite.surjective_of_injective inj
  refine Subset.antisymm e.1 (convexHull_min ?_ g.convex)
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := onto j
  rw [hs]
  exact (g.corners i).1

theorem Quad.center_forces (g : Quad) {S : Set X} (e : IsExtreme ℝ g.body S)
    (c : Convex ℝ S) {z} (hz : z ∈ S)
    (u : z ∈ openSegment ℝ (g.v 0) (g.v 2)) (v : z ∈ openSegment ℝ (g.v 1) (g.v 3)) :
    g.body ⊆ S := by
  have p := e.2 (g.corners 0).1 (g.corners 2).1 hz u
  have r := e.2 (g.corners 1).1 (g.corners 3).1 hz v
  refine convexHull_min ?_ c
  rintro _ ⟨i,rfl⟩
  rcases (by decide : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) i with h|h|h|h
  · exact h.symm ▸ p.1
  · exact h.symm ▸ r.1
  · exact h.symm ▸ p.2
  · exact h.symm ▸ r.2

namespace Output
variable (M : Output Q)

theorem corner_on_quad {j : Fin M.H} {g : Quad}
    (h : Facet (M.mesh.cell j).body g.body) {x} (hx : x ∈ g.body) {i}
    (v : x ∈ range (M.mesh.cell i).corner) : x ∈ range g.v := by
  have hj := M.mesh.vertex_transfer (i:=i) (j:=j) v (h.1.2.2.2.1 hx)
  rw [← (M.mesh.cell j).vertices] at hj
  exact extremePoints_convexHull_subset
    (inter_extremePoints_subset_extremePoints_of_subset h.1.2.2.2.1 ⟨hx,hj⟩)

theorem exact_vertices (x : X) :
    (x ∈ frontier K ∧ ∃ i, x ∈ range (M.mesh.cell i).corner) ↔
      ∃ f, x ∈ range (Q.quad f).v := by
  constructor
  · rintro ⟨hx,i,v⟩
    obtain ⟨f,hf⟩ := (Q.skin x).mp hx
    obtain ⟨j,hj⟩ := M.boundary_face f
    exact ⟨f,M.corner_on_quad (i:=i) hj hf v⟩
  · rintro ⟨f,a,rfl⟩
    obtain ⟨j,hj⟩ := M.boundary_face f
    refine ⟨(Q.skin _).mpr ⟨f,((Q.quad f).corners a).1⟩,j,?_⟩
    rw [← (M.mesh.cell j).vertices]
    exact hj.1.2.2.2.extremePoints_subset_extremePoints ((Q.quad f).corners a)

/-- A contact at the crossing of the diagonals of a mesh facet already
    determines the entire prescribed boundary face. -/
theorem diagonal_contact {g : Quad} {i} (h : Facet (M.mesh.cell i).body g.body)
    {z} (hz : z ∈ frontier K)
    (u : z ∈ openSegment ℝ (g.v 0) (g.v 2)) (v : z ∈ openSegment ℝ (g.v 1) (g.v 3)) :
    ∃ f, g.body = (Q.quad f).body := by
  obtain ⟨f,hf⟩ := (Q.skin _).mp hz
  obtain ⟨j,hj⟩ := M.boundary_face f
  have a := h.1.2.2.2
  have b := hj.1.2.2.2
  have meet : IsExtreme ℝ g.body (g.body ∩ (Q.quad f).body) := by
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy z hz hxy
    obtain ⟨p,r⟩ := (M.mesh.meet i j).2 (a.1 hx) (a.1 hy) ⟨a.1 hz.1,b.1 hz.2⟩ hxy
    have s := b.2 p.2 r.2 hz.2 hxy
    exact ⟨⟨hx,s.1⟩,hy,s.2⟩
  have pz := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 u
  have sub : g.body ⊆ (Q.quad f).body :=
    fun _ hx => (g.center_forces meet (g.convex.inter (Q.quad f).convex) ⟨pz,hf⟩ u v hx).2
  exact ⟨f,Quad.rigid ((M.mesh.transfer a (sub.trans b.1)).mono b.1 sub)⟩

theorem exact_facets (S : Set X) :
    ((∃ i, Facet (M.mesh.cell i).body S) ∧ S ⊆ frontier K) ↔
      ∃ f, S = (Q.quad f).body := by
  constructor
  · rintro ⟨⟨i,hi⟩,sub⟩
    obtain ⟨r,eq⟩ := (M.listed i S).mp hi
    subst S
    let g := M.face (M.inc.slot i r)
    obtain ⟨z,u,v⟩ := g.diagonals
    exact M.diagonal_contact hi (sub (g.convex.openSegment_subset (g.corners 0).1
      (g.corners 2).1 u)) u v
  · rintro ⟨f,rfl⟩
    exact ⟨M.boundary_face f,fun x hx => (Q.skin x).mpr ⟨f,hx⟩⟩

/-- If an open mesh edge touches the boundary, it lies wholly in a
    prescribed quadrilateral. Its endpoints cannot be opposite corners,
    since all three edges of a mesh triangle would have odd sum. -/
theorem edge_contact (compact : IsCompact K) {x y z : X} (e : M.mesh.Edge x y)
    (hz : z ∈ frontier K) (hz' : z ∈ openSegment ℝ x y) :
    ∃ j, TriangleSystem.Joins (Q.edges j) x y := by
  obtain ⟨f,hf⟩ := (Q.skin _).mp hz
  obtain ⟨j,hj⟩ := M.boundary_face f
  obtain ⟨i,ei⟩ := (show ∃ i, Occurs (M.mesh.cell i) x y from e)
  have ej := M.mesh.edge_transfer (i:=i) (j:=j) ei hz' (hj.1.2.2.2.1 hf)
  obtain ⟨ne,ex⟩ := (edge_iff _ _ _).mp ej
  obtain ⟨hx,hy⟩ := hj.1.2.2.2.2 (ex.1 (left_mem_segment ℝ x y))
    (ex.1 (right_mem_segment ℝ x y)) hf hz'
  obtain ⟨u,v,_,hu,hv⟩ := ej
  obtain ⟨a,rfl⟩ := M.corner_on_quad (i:=j) hj hx ⟨u,hu⟩
  obtain ⟨b,rfl⟩ := M.corner_on_quad (i:=j) hj hy ⟨v,hv⟩
  rcases (by decide : ∀ a b : Fin 4, a = b ∨ b = a+1 ∨ a = b+1 ∨ b = a+1+1) a b
      with eq|eq|eq|eq
  · exact (ne (congrArg (Q.quad f).v eq)).elim
  · subst b
    exact ⟨_,Q.ends f a⟩
  · subst a
    exact ⟨Q.face_edge f b,Or.symm (Q.ends f b)⟩
  · subst b
    obtain ⟨φ,sym,edge,closed⟩ := M.mesh.global_cocycle compact
    have one (k : Fin 4) : φ ((Q.quad f).v k) ((Q.quad f).v (k+1)) = true := by
      have h := edge _ _ (M.original_edges (Q.face_edge f k))
      rcases Q.ends f k with p|p
      · rw [p] at h
        exact h
      · rw [p] at h
        exact (sym _ _).trans h
    have c (k) := ((Q.quad f).corners k).1
    have bad := closed _ (Q.quad f).convex (hj.1.2.2.2.1.trans (M.mesh.subset j))
      _ (c a) _ (c (a+1)) _ (c (a+1+1))
    rw [one,one,sym _ ((Q.quad f).v a),edge _ _ e] at bad
    contradiction

theorem exact_edges (compact : IsCompact K) (x y : X) :
    (M.mesh.Edge x y ∧ segment ℝ x y ⊆ frontier K) ↔
      ∃ j, TriangleSystem.Joins (Q.edges j) x y := by
  constructor
  · rintro ⟨e,sub⟩
    have mid : (1/2 : ℝ) • x + (1/2 : ℝ) • y ∈ openSegment ℝ x y :=
      ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
    exact M.edge_contact compact e (sub (openSegment_subset_segment ℝ x y mid)) mid
  · rintro ⟨j,h⟩
    obtain ⟨f,_,ex⟩ := Q.side j
    have sub : segment ℝ (Q.edges j).1 (Q.edges j).2 ⊆ frontier K :=
      fun z hz => (Q.skin z).mpr ⟨f,ex.1 hz⟩
    have e := M.original_edges j
    rcases h with h|h
    · rw [h] at sub e
      exact ⟨e,sub⟩
    · rw [h] at sub e
      obtain ⟨i,ei⟩ := (show ∃ i, Occurs (M.mesh.cell i) y x from e)
      have pair := (edge_iff _ _ _).mp ei
      rw [segment_symm] at sub pair
      exact ⟨⟨i,(edge_iff _ _ _).mpr ⟨pair.1.symm,pair.2⟩⟩,sub⟩

#print axioms edge_contact
#print axioms exact_edges

#print axioms Quad.rigid
#print axioms Quad.center_forces
#print axioms corner_on_quad
#print axioms exact_vertices
#print axioms diagonal_contact
#print axioms exact_facets

end Output
end PolyHex.Prescribed
