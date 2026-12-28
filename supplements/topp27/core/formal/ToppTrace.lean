import ToppRim

/-! The prescribed edge trace, temporary diagonals and local potentials. -/
namespace PolyHex.Topp
open Set Cubical Prescribed
open scoped Classical
variable {K : Set X} {F q n : ℕ}

noncomputable def surfaceValue (Q : Grid K F q) (S : Set X) : Bit :=
  if ∃ f j, S = segment ℝ ((Q.quad f).v j) ((Q.quad f).v (j+1)) then 1 else 0

theorem surface_side (Q : Grid K F q) (f : Fin F) (j : Fin 4) :
    surfaceValue Q (segment ℝ ((Q.quad f).v j) ((Q.quad f).v (j+1))) = 1 :=
  if_pos ⟨f,j,rfl⟩

theorem surface_diagonal (Q : Grid K F q) (f : Fin F) :
    surfaceValue Q (segment ℝ ((Q.quad f).v 2) ((Q.quad f).v 0)) = 0 := by
  apply if_neg
  rintro ⟨g,j,eq⟩
  apply Q.diag_off_edges (fun _ => false) f (Q.face_edge g j)
  rw [Q.face_edge_eq,← eq,segment_symm]
  exact Q.diag_mem (fun _ => false) f

theorem surface_closed (Q : Grid K F q) (f : Fin F) (b : Bool) :
    rim (surfaceValue Q) (halfQuad (Q.quad f) false b) = 0 := by
  let v := (Q.quad f).v
  cases b
  · change rim (surfaceValue Q) (convexHull ℝ {v 0,v 1,v 2}) = 0
    rw [rim_tri _ ((Q.quad f).three 0 1 2 (by decide) (by decide) (by decide))]
    have e : surfaceValue Q (segment ℝ (v 0) (v 1)) = 1 := surface_side Q f 0
    have g : surfaceValue Q (segment ℝ (v 1) (v 2)) = 1 := surface_side Q f 1
    unfold v at e g
    rw [e,g,surface_diagonal]
    decide
  · change rim (surfaceValue Q) (convexHull ℝ {v 0,v 3,v 2}) = 0
    rw [rim_tri _ ((Q.quad f).three 0 3 2 (by decide) (by decide) (by decide))]
    have e : surfaceValue Q (segment ℝ (v 3) (v 0)) = 1 := surface_side Q f 3
    have g : surfaceValue Q (segment ℝ (v 2) (v 3)) = 1 := surface_side Q f 2
    unfold v at e g
    rw [segment_symm ℝ ((Q.quad f).v 0) ((Q.quad f).v 3),
      segment_symm ℝ ((Q.quad f).v 3) ((Q.quad f).v 2),e,g,surface_diagonal]
    decide

theorem realise_side {Q : Grid K F q} (r : Compatible Q (fun _ => false) n)
    (f : Fin F) (j : Fin 4) :
    ∃ i, (Q.quad f).v j ∈ range (r.vertices i) ∧
      (Q.quad f).v (j+1) ∈ range (r.vertices i) := by
  have half (b : Bool) : ∃ i, ∀ a, halfTriple (Q.quad f) false b a ∈ range (r.vertices i) := by
    obtain ⟨⟨i,fac⟩,_⟩ := (r.skin (halfQuad (Q.quad f) false b)).mpr ⟨f,b,rfl⟩
    rw [← half_hull] at fac
    have sub := fac.1.2.2.2.extremePoints_subset_extremePoints
    rw [FlagContact.simplex_vertices (half_independent _ _ _),Tet,
      FlagContact.simplex_vertices (r.independent i)] at sub
    exact ⟨i,fun a => sub (mem_range_self a)⟩
  obtain ⟨i,hi⟩ := half false
  obtain ⟨k,hk⟩ := half true
  fin_cases j
  · exact ⟨i,hi 0,hi 1⟩
  · exact ⟨i,hi 1,hi 2⟩
  · exact ⟨k,hk 2,hk 1⟩
  · exact ⟨k,hk 1,hk 0⟩

noncomputable def edgeVal (u : Set X → Bit) (x y : X) : Bit :=
  if x = y then 0 else u (segment ℝ x y)

theorem edgeVal_symm (u : Set X → Bit) (x y : X) : edgeVal u x y = edgeVal u y x := by
  by_cases h : x = y
  · rw [h]
  rw [edgeVal,edgeVal,if_neg h,if_neg (Ne.symm h),segment_symm]

theorem closed_tet (u : Set X → Bit) {v : Fin 4 → X} (ind : AffineIndependent ℝ v)
    (h : ∀ j, rim u (opposite v j) = 0) :
    ∀ a ∈ range v, ∀ x ∈ range v, ∀ y ∈ range v,
      edgeVal u a y - edgeVal u a x = edgeVal u x y := by
  rintro a ⟨i,rfl⟩ x ⟨j,rfl⟩ y ⟨k,rfl⟩
  have loop (z : X) : edgeVal u z z = 0 := if_pos rfl
  by_cases ij : i = j
  · subst j; rw [loop,sub_zero]
  by_cases ik : i = k
  · subst k
    rw [loop,edgeVal_symm u (v j) (v i)]
    exact (by decide : ∀ s : Bit, 0 - s = s) _
  by_cases jk : j = k
  · subst k; rw [loop,sub_self]
  let w : Fin 3 → Fin 4 := ![i,j,k]
  have wi : Function.Injective w := by
    intro a b eq
    fin_cases a <;> fin_cases b <;>
      simp [w,ij,ik,jk,Ne.symm ij,Ne.symm ik,Ne.symm jk] at eq ⊢
  have tri : AffineIndependent ℝ (v ∘ w) := ind.comp_embedding ⟨w,wi⟩
  have f : Facet (Tet v) (Tri (v ∘ w)) := TriangleNeighbors.facet ind tri
    (PyramidFaces.subset_extreme ind (range_comp_subset_range w v))
  obtain ⟨l,eq,_⟩ := (tet_facet_iff ind _).mp f
  have e := h l
  rw [eq,rim_eval u tri] at e
  change u (segment ℝ (v i) (v j)) + u (segment ℝ (v j) (v k)) +
    u (segment ℝ (v k) (v i)) = 0 at e
  rw [segment_symm ℝ (v k) (v i)] at e
  simp only [edgeVal,if_neg (ind.injective.ne ij),if_neg (ind.injective.ne ik),
    if_neg (ind.injective.ne jk)]
  exact (by decide : ∀ a b c : Bit, a + b + c = 0 → c - a = b) _ _ _ e

#print axioms surface_closed
#print axioms realise_side
#print axioms closed_tet
end PolyHex.Topp
