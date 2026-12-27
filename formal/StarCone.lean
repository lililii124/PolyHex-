import ConeGrid

/-!
# Coning a triangulated shell from a visibility center

The shell can be the boundary of a local region. Its triangles need
not be half-quadrilaterals of a global grid.
-/

namespace PolyHex.Prescribed
open Set Cubical

structure Shell (S : Set X) (n : ℕ) where
  vertices : Fin n → Fin 3 → X
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  nodup : Function.Injective (fun i => Tri (vertices i))
  cover : ∀ x, x ∈ frontier S ↔ ∃ j, x ∈ Tri (vertices j)
  contact : ∀ i j, IsExtreme ℝ (Tri (vertices i)) (Tri (vertices i) ∩ Tri (vertices j))

namespace Shell

variable {S : Set X} {n : ℕ}

abbrev coned (s : Shell S n) (z : X) (i : Fin n) : Fin 4 → X := Fin.cons z (s.vertices i)

structure Filling (s : Shell S n) where
  center : X
  inside : center ∈ interior S
  rational : RationalPoint center
  independent : ∀ i, AffineIndependent ℝ (s.coned center i)
  nodup : Function.Injective (fun i => Tet (s.coned center i))
  cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ Tet (s.coned center i)
  contact : ∀ i j, IsExtreme ℝ (Tet (s.coned center i))
    (Tet (s.coned center i) ∩ Tet (s.coned center j))
  base : ∀ i, Facet (Tet (s.coned center i)) (Tri (s.vertices i))
  back : ∀ i, Tet (s.coned center i) ∩ frontier S = Tri (s.vertices i)

abbrev Filling.vertices {s : Shell S n} (f : s.Filling) : Fin n → Fin 4 → X :=
  s.coned f.center

variable (s : Shell S n)

theorem on_frontier (i : Fin n) : Tri (s.vertices i) ⊆ frontier S :=
  fun x hx => (s.cover x).mpr ⟨i,hx⟩

/-- A specified rational visibility center produces one tetrahedron for
    every triangle. Tracing each one back to the shell proves injectivity. -/
theorem fill_at (hc : IsCompact S) {z : X} (hz : z ∈ S) (vis : Cone.Visible S z)
    (rat : RationalPoint z) : ∃ f : s.Filling, f.center = z := by
  let A := fun i => Tri (s.vertices i)
  have cv (i) : Convex ℝ (A i) := convex_convexHull ℝ _
  have cl (i) : IsClosed (A i) := (finite_range (s.vertices i)).isCompact_convexHull.isClosed
  have faces : (⋃ i, A i) = frontier S := by
    ext x
    exact mem_iUnion.trans (s.cover x).symm
  obtain ⟨cover,_,trace,overlap⟩ :=
    Cone.convex_coning A hc.isClosed hc.isBounded hz vis faces cl cv
  have ind (i) : AffineIndependent ℝ (s.coned z i) :=
    ConeSimplex.affine_cons hc.isClosed hz vis (s.independent i) (s.on_frontier i)
  have eq (i) : Tet (s.coned z i) = convexHull ℝ (insert z (A i)) :=
    PyramidFaces.tet_eq z (s.vertices i)
  have back (i) : Tet (s.coned z i) ∩ frontier S = A i := by
    rw [eq]
    exact trace i
  refine ⟨⟨z,Cone.center_interior hz vis,rat,ind,?_,?_,?_,?_,back⟩,rfl⟩
  · intro i j same
    apply s.nodup
    exact (back i).symm.trans ((congrArg (fun C => C ∩ frontier S) same).trans (back j))
  · intro x
    have all : (⋃ i, Tet (s.coned z i)) = S := by
      simp_rw [eq]
      exact cover
    exact (congrArg (fun C : Set X => x ∈ C) all.symm).to_iff.trans mem_iUnion
  · intro i j
    rw [eq,eq,overlap]
    exact PyramidFaces.cone_extreme (ind i) ((cv i).inter (cv j)) (s.contact i j)
  · intro i
    rw [eq]
    exact PyramidFaces.base_facet (ind i)

theorem fill (hc : IsCompact S) (h : HasKernel S) : Nonempty s.Filling := by
  obtain ⟨W,op,ne,sub,vis⟩ := h
  obtain ⟨z,hz,rat⟩ := PolyHex.Rational.open_choice op ne
  obtain ⟨f,_⟩ := s.fill_at hc (sub hz) (vis z hz) rat
  exact ⟨f⟩

namespace Filling

variable {s : Shell S n} (f : s.Filling)

/-- No additional boundary facets occur. -/
theorem skin (B : Set X) :
    ((∃ i, Facet (Tet (f.vertices i)) B) ∧ B ⊆ frontier S) ↔
      ∃ i, B = Tri (s.vertices i) := by
  constructor
  · rintro ⟨⟨i,face⟩,sub⟩
    refine ⟨i,face.2 _ (f.base i).1 ?_⟩
    rw [← f.back i]
    exact subset_inter face.1.2.2.2.1 sub
  · rintro ⟨i,rfl⟩
    exact ⟨⟨i,f.base i⟩,s.on_frontier i⟩

theorem rational_vertices (h : ∀ i j, RationalPoint (s.vertices i j)) :
    ∀ i j, RationalPoint (f.vertices i j) := by
  intro i j
  refine Fin.cases ?_ ?_ j
  · exact f.rational
  · intro a
    exact h i a

end Filling

#print axioms on_frontier
#print axioms fill_at
#print axioms fill
#print axioms Filling.skin
#print axioms Filling.rational_vertices

end Shell
end PolyHex.Prescribed
