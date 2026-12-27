import Cochains
import CellCount
import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# The formal target and the closed directions

The target is a proposition, not a theorem declaration. There is deliberately
no constant supplying a construction. In particular the type Output is the
full indexed geometric complex, including the facet table, and has no field
asserting either condition of the theorem.
-/

namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q T : ℕ}

def Tet (v : Fin 4 → X) := convexHull ℝ (range v)

/-- The two triangles for either diagonal of a fixed boundary face.
    Changing the starting corner from 0 to 1 switches the diagonal. -/
def halfQuad (g : Quad) (diagonal other : Bool) : Set X :=
  let i : Fin 4 := if diagonal then 1 else 0
  let j : Fin 4 := if other then i+3 else i+1
  convexHull ℝ {g.v i, g.v j, g.v (i+2)}

/-- The entire boundary triangulation is prescribed on both sides of the
    equivalence in 'skin'. No additional boundary triangles are allowed. -/
structure Compatible (Q : Grid K F q) (diag : Fin F → Bool) (T : ℕ) where
  vertices : Fin T → Fin 4 → X
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  nodup : Function.Injective (fun i => Tet (vertices i))
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ Tet (vertices i)
  contact : ∀ i j, IsExtreme ℝ (Tet (vertices i)) (Tet (vertices i) ∩ Tet (vertices j))
  skin : ∀ S, ((∃ i, Facet (Tet (vertices i)) S) ∧ S ⊆ frontier K) ↔
    ∃ f b, S = halfQuad (Q.quad f) (diag f) b

def HasMesh (Q : Grid K F q) := Nonempty (Output Q)

/-- These are the outstanding universal obligations. -/
def Sufficient : Prop :=
  ∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q, Conditions Q → HasMesh Q

def RationalClaim : Prop :=
  ∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q, Conditions Q →
    Q.Rational → ∃ M : Output Q, M.Rational

def LinearClaim : Prop :=
  ∃ c : ℕ, ∀ {K : Set X} {F q T : ℕ}, Domain K → ∀ Q : Grid K F q,
    Conditions Q → ∀ diag, Nonempty (Compatible Q diag T) →
      ∃ M : Output Q, M.H ≤ c * T

/-- The three assertions of the paper in one explicit type. -/
def TheoremOne : Prop :=
  (∀ {K : Set X} {F q : ℕ}, Domain K → ∀ Q : Grid K F q, HasMesh Q ↔ Conditions Q) ∧
    RationalClaim ∧ LinearClaim

theorem only_if (d : Domain K) (Q : Grid K F q) : HasMesh Q → Conditions Q :=
  necessity d Q

theorem no_mesh_of_odd_faces (d : Domain K) (Q : Grid K F q)
    (odd : F % 2 = 1) : ¬ HasMesh Q := by
  intro m
  exact Nat.zero_ne_one (((only_if d Q m).1).symm.trans odd)

theorem no_mesh_of_odd_chain (d : Domain K) (Q : Grid K F q)
    {v : Fin q → Bool} (chain : NullBoundary Q v) (odd : Boundary.parity v = true) :
    ¬ HasMesh Q := by
  intro m
  have h := (only_if d Q m).2 v chain
  rw [odd] at h
  contradiction

/-- No comparison between two cellular homology theories is needed.
    The input tetrahedra can have arbitrary intersections with the output cells. -/
theorem matrix_necessity {m n d : ℕ} {U : Fin m → Fin n → Bool}
    {D : Fin m → Fin d → Bool} {O : Fin m → Fin q → Bool}
    (Q : Grid K F q) (M : Output Q) (hK : IsCompact K)
    (G : TriangleSystem.Data K U D O) (same : G.original = Q.edges) :
    Parity.Solvable U (Boundary.rhs O) ∧ ¬ Boundary.OddOriginalBoundary U D O := by
  obtain ⟨φ,sym,edge,closed⟩ := M.mesh.global_cocycle hK
  exact TriangleSystem.of_phi G φ sym (fun i => by
    rw [same]
    exact edge _ _ (M.original_edges i)) closed

/-- The count is derived from a run with a matching list of actual cells,
    not from an assumption about the total number of cells. A run and its
    local budget records still have to be produced by the construction. -/
theorem size_of_run {Q : Grid K F q} (M : Output Q) (run : CellCount.Run)
    (emitted : run.Output (List.ofFn M.mesh.cell)) :
    M.H ≤ 734868 * run.T + 80276 ∧ M.H ≤ 815144 * run.T := by
  simpa only [List.length_ofFn] using emitted.bounds

/-- The precise logical remainder after the proved necessary direction. -/
theorem remaining : TheoremOne ↔ Sufficient ∧ RationalClaim ∧ LinearClaim := by
  constructor
  · rintro ⟨iff,r,l⟩
    exact ⟨fun d Q => (iff d Q).mpr,r,l⟩
  · rintro ⟨s,r,l⟩
    exact ⟨fun d Q => ⟨only_if d Q,s d Q⟩,r,l⟩

#print axioms only_if
#print axioms no_mesh_of_odd_faces
#print axioms no_mesh_of_odd_chain
#print axioms matrix_necessity
#print axioms size_of_run
#print axioms remaining

end PolyHex.Prescribed
