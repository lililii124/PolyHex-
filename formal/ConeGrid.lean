import HalfFacets
import PyramidFaces
import ConeSimplex

/-!
# Coning a prescribed surface triangulation

Every tetrahedron has one face on the frontier. Taking the trace on
the frontier proves that two indices cannot name the same tetrahedron,
and maximality identifies all exterior facets.
-/

namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q T : ℕ}

def Tri (t : Fin 3 → X) := convexHull ℝ (range t)

/-- A visibility center suffices. All tetrahedron vertices, contacts, and
    exterior facets are produced here from the boundary triangles. -/
theorem cone_grid (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool)
    (v : Fin T → Fin 3 → X)
    (ind : ∀ i, AffineIndependent ℝ (v i))
    (different : Function.Injective (fun i => Tri (v i)))
    (meet : ∀ i j, IsExtreme ℝ (Tri (v i)) (Tri (v i) ∩ Tri (v j)))
    (skin : ∀ x, x ∈ frontier K ↔ ∃ i, x ∈ Tri (v i))
    (prescribed : ∀ S, (∃ i, S = Tri (v i)) ↔
      ∃ f b, S = halfQuad (Q.quad f) (diag f) b)
    (z : X) (hz : z ∈ K) (vis : Cone.Visible K z) :
    ∃ tri : Compatible Q diag T, ∀ i, tri.vertices i = Fin.cons z (v i) := by
  let A := fun i => Tri (v i)
  let w := fun i => (Fin.cons z (v i) : Fin 4 → X)
  have sub (i) : A i ⊆ frontier K := fun x hx => (skin x).mpr ⟨i,hx⟩
  have cv (i) : Convex ℝ (A i) := convex_convexHull ℝ _
  have cl (i) : IsClosed (A i) := (finite_range (v i)).isCompact_convexHull.isClosed
  have faces : (⋃ i, A i) = frontier K := by
    ext x
    exact mem_iUnion.trans (skin x).symm
  obtain ⟨cover,_,trace,overlap⟩ :=
    Cone.convex_coning A d.compact.isClosed d.compact.isBounded hz vis faces cl cv
  have full (i) : AffineIndependent ℝ (w i) :=
    ConeSimplex.affine_cons d.compact.isClosed hz vis (ind i) (sub i)
  have eq (i) : Tet (w i) = convexHull ℝ (insert z (A i)) :=
    PyramidFaces.tet_eq z (v i)
  have top (i) : Facet (Tet (w i)) (A i) := by
    rw [eq]
    exact PyramidFaces.base_facet (full i)
  have back (i) : Tet (w i) ∩ frontier K = A i := by
    rw [eq]
    exact trace i
  refine ⟨⟨w,full,?_,?_,?_,?_⟩,fun _ => rfl⟩
  · intro i j he
    apply different
    exact (back i).symm.trans ((congrArg (fun S => S ∩ frontier K) he).trans (back j))
  · intro x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, convexHull ℝ (insert z (A i))
        from cover.symm ▸ h)
      exact ⟨i,(eq i).symm ▸ hi⟩
    · rintro ⟨i,hi⟩
      rw [eq] at hi
      exact (show (⋃ i, convexHull ℝ (insert z (A i))) ⊆ K from cover.subset)
        (mem_iUnion.mpr ⟨i,hi⟩)
  · intro i j
    rw [eq,eq,overlap]
    exact PyramidFaces.cone_extreme (full i) ((cv i).inter (cv j)) (meet i j)
  · intro S
    rw [← prescribed]
    constructor
    · rintro ⟨⟨i,f⟩,h⟩
      refine ⟨i,f.2 (A i) (top i).1 ?_⟩
      rw [← back]
      exact subset_inter f.1.2.2.2.1 h
    · rintro ⟨i,rfl⟩
      exact ⟨⟨i,top i⟩,sub i⟩

/-- Rationality of the visibility center is the only extra choice
    required when the prescribed vertices are rational. -/
theorem rational_cone (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool)
    (kernel : HasKernel K) (v : Fin T → Fin 3 → X)
    (ind : ∀ i, AffineIndependent ℝ (v i))
    (different : Function.Injective (fun i => Tri (v i)))
    (meet : ∀ i j, IsExtreme ℝ (Tri (v i)) (Tri (v i) ∩ Tri (v j)))
    (skin : ∀ x, x ∈ frontier K ↔ ∃ i, x ∈ Tri (v i))
    (prescribed : ∀ S, (∃ i, S = Tri (v i)) ↔
      ∃ f b, S = halfQuad (Q.quad f) (diag f) b)
    (rat : Q.Rational → ∀ i j, RationalPoint (v i j)) :
    ∃ tri : Compatible Q diag T, Q.Rational → tri.Rational := by
  obtain ⟨W,o,ne,sub,vis⟩ := kernel
  obtain ⟨z,hz,hq⟩ := PolyHex.Rational.open_choice o ne
  obtain ⟨tri,eq⟩ := cone_grid d Q diag v ind different meet skin prescribed z (sub hz) (vis z hz)
  refine ⟨tri,?_⟩
  intro r i j
  rw [eq]
  refine Fin.cases ?_ ?_ j
  · exact hq
  · intro a
    rw [Fin.cons_succ]
    exact rat r i a

#print axioms cone_grid
#print axioms rational_cone

end PolyHex.Prescribed
