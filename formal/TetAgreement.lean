import CommonVertices

/-!
# Pairwise conformity of the complete tetrahedral refinement

The proof uses the actual intersection of each pair of tetrahedra.
No connectedness assumption on a star or on a path is required.
-/
namespace PolyHex.TetCover
open Set Cubical Prescribed TileRule
noncomputable section
variable {m : ℕ} {R : Set X} (C : TetCover m R)
  {J : Fin m → Type} {w : Weight} {Z : TileRule.Relation}
  (L : ∀ i, HexFilling (Tet (C.v i)) (J i)) (h : ∀ i, Ready w Z (L i) (C.v i))

include h in
theorem agree : HexFilling.Agree L := by
  intro i j ne p hp hq
  let V := range (C.v i) ∩ range (C.v j)
  have mem : p ∈ convexHull ℝ V := (C.vertices_meet i j).subset ⟨hp,hq⟩
  have small : V.ncard < 4 := C.shared_bound ne
  have use : V.ncard ≠ 0 := by
    intro eq
    have empty : V = ∅ := (ncard_eq_zero ((finite_range _).inter_of_left _)).mp eq
    rw [empty,convexHull_empty] at mem
    exact mem
  rcases (show V.ncard = 1 ∨ V.ncard = 2 ∨ V.ncard = 3 from by omega) with one|two|three
  · obtain ⟨x,eq⟩ := ncard_eq_one.mp one
    have hx : x ∈ V := eq.symm ▸ mem_singleton x
    rw [eq,convexHull_singleton] at mem
    exact ⟨_,mem,(h i).vertex (C.rank i) hx.1,(h j).vertex (C.rank j) hx.2⟩
  · obtain ⟨x,y,xy,eq⟩ := ncard_eq_two.mp two
    have hx : x ∈ V := by rw [eq]; simp
    have hy : y ∈ V := by rw [eq]; simp
    rw [eq,convexHull_pair] at mem
    exact (h i).common_edge (h j) (C.rank i) (C.rank j) hx hy xy mem
  · obtain ⟨s,x,y,sx,sy,xy,eq⟩ := ncard_eq_three.mp three
    have hs : s ∈ V := by rw [eq]; simp
    have hx : x ∈ V := by rw [eq]; simp
    have hy : y ∈ V := by rw [eq]; simp
    rw [eq,← LocalSplit.branch_tri] at mem
    obtain ⟨Q,hp,hl,hr⟩ := (h i).common_triangle (h j) hs hx hy sx sy xy p mem
    exact ⟨Q,hp,(L i).face_of_facet hl,(L j).face_of_facet hr⟩

theorem covered (x) : x ∈ R ↔ ∃ i, x ∈ Tet (C.v i) := by rw [← mem_iUnion,C.cover]

def refined : HexFilling R (Σ i, J i) :=
  HexFilling.join L C.covered C.strict_private (C.agree L h)

theorem refined_facet (S) :
    (C.refined L h).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  HexFilling.join_facet L _ _ _

theorem refined_rational : (C.refined L h).Rational ↔ ∀ i, (L i).Rational :=
  HexFilling.join_rat L _ _ _

theorem refined_mixed (t : Fin 3 → X) (ind : AffineIndependent ℝ t)
    (sub : ∃ i, range t ⊆ range (C.v i)) (diff : ¬ Z (t 0) (t 1)) (same : Z (t 1) (t 2)) :
    Mixed w (C.refined L h) (t 0) (t 1) (t 2) := by
  obtain ⟨i,hi⟩ := sub
  have inc (k) := hi (mem_range_self k)
  have neq {a b} (ab : a ≠ b) : t a ≠ t b := fun e => ab (ind.injective e)
  have hit := ((h i).traces (inc 0) (inc 1) (inc 2)
    (neq (by decide)) (neq (by decide)) (neq (by decide)) same).1 diff
  exact LocalSplit.carried_mono hit (fun S hs => (C.refined_facet L h S).mpr ⟨i,hs⟩)

#print axioms agree
#print axioms covered
#print axioms refined
#print axioms refined_facet
#print axioms refined_rational
#print axioms refined_mixed
end
end PolyHex.TetCover
