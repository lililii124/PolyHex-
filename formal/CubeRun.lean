import CubeOutput
import KernelStart

/-!
# Test the geometric assembly and face-numbering arguments on an actual grid

The resulting output is built from the part, its quadrilaterals and their
mates. No facet numbering from the pre-existing example is supplied.
-/
namespace PolyHex.CubeExample
open Set Cubical Prescribed
noncomputable section

def exampleParts : Pieces cube where
  n := 1
  region := fun _ => cube
  cover := fun _ => ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩
  count := fun _ => 1
  part := fun _ => mesh
  interfaces := fun _ _ ne => (ne (Subsingleton.elim _ _)).elim
  H := 1
  index := ⟨fun _ => ⟨0,0⟩,fun _ => 0,fun _ => Subsingleton.elim _ _,
    fun ⟨i,j⟩ => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)⟩
  full := fun _ _ => ⟨_,center_interior⟩
  witness := by
    intro i a
    refine ⟨_,interior_subset center_interior,?_⟩
    intro j b _
    have eq : j = i := Subsingleton.elim _ _
    subst j
    exact congrArg (Sigma.mk i) (Subsingleton.elim _ _)
  side := fun p => quad p.2
  distinct := fun _ => quad_unique
  local_facets := by
    intro i S
    change Facet cube S ↔ ∃ r, (quad r).body = S
    rw [facet_iff]
    exact exists_congr fun f => by rw [quad_body]

theorem examplePairs : Pairing.Mates grid exampleParts.side := by
  change Pairing.Mates (H:=1) grid (fun p => quad p.2)
  constructor
  · intro f
    refine ⟨(0,f),rfl,?_⟩
    intro p h
    exact Prod.ext (Subsingleton.elim _ _) (quad_unique h)
  · intro p no
    exact (no p.2 rfl).elim

theorem reassembled :
    ∃ M : Output grid, M.H = 1 ∧ M.Rational ∧ ExactBoundary grid M := by
  obtain ⟨M,size,rat,_⟩ := exampleParts.realize examplePairs
  exact ⟨M,size,rat (fun _ _ u => rational_corner u), M.exact domain.compact⟩

theorem marked_cube :
    Bipartite grid ∧ Nonempty (Marking grid) ∧ Nonempty grid.Selection := by
  obtain ⟨M,_⟩ := reassembled
  have h := M.necessary domain.compact
  exact ⟨((convex_criterion domain cube_convex grid).mp h).2,
    ((conditions_iff_marks domain grid).mp h).2,grid.selection_exists⟩

theorem cube_bound {diag T} (tri : Compatible grid diag T) :
    ∃ M : Output grid, ExactBoundary grid M ∧ M.Rational ∧ M.H ≤ T := by
  obtain ⟨M,size,rat,exactly⟩ := reassembled
  obtain ⟨i,_⟩ := (tri.cover _).mp (interior_subset center_interior)
  exact ⟨M,exactly,rat,by rw [size]; exact Nat.zero_lt_of_lt i.isLt⟩

/-- The triangulation premise and the bound are exercised together.
    Every one of the 64 choices of boundary diagonals is covered. -/
theorem cube_pipeline (diag : Fin 6 → Bool) :
    Domain cube ∧ Conditions grid ∧ grid.Rational ∧
    (∃ tri : Compatible grid diag 12, tri.Rational ∧
      ∃ E : Marking grid, ∃ L : Fin 12 → X → Bool,
        ∀ i, Labels (Marking.edge E) (Tet (tri.vertices i)) (L i)) ∧
    (∃ M : Output grid, M.H = 1 ∧ M.Rational ∧ ExactBoundary grid M) := by
  obtain ⟨tri,r⟩ := start_convex domain cube_convex grid diag
  obtain ⟨_,⟨E⟩,_⟩ := marked_cube
  obtain ⟨L,h,_⟩ := Marking.tetrahedra E tri (fun _ => false)
  exact ⟨domain,full_example.2.1,rational_input,⟨tri,r rational_input,E,L,fun i => (h i).2⟩,
    reassembled⟩

#print axioms cube_pipeline
#print axioms exampleParts
#print axioms examplePairs
#print axioms reassembled
#print axioms marked_cube
#print axioms cube_bound

end
end PolyHex.CubeExample
