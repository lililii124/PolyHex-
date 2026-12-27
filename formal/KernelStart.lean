import BoundaryTriangles
import ConeGrid
import KernelMarks

/-!
# A compatible triangulation for every solid with an open kernel

The diagonal assignment can vary independently across faces. There are
exactly two tetrahedra per face. The last bounds on *hexahedra* still
require the missing local construction.
-/

namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q : ℕ}

theorem start_kernel (d : Domain K) (ker : HasKernel K) (Q : Grid K F q)
    (diag : Fin F → Bool) :
    ∃ tri : Compatible Q diag (2*F), Q.Rational → tri.Rational := by
  let e := triangleNumbering F
  let v := fun i => halfTriple (Q.quad (e i).1) (diag (e i).1) (e i).2
  have hull (i) : Tri (v i) = Q.triangle diag (e i) :=
    half_hull (Q.quad (e i).1) (diag (e i).1) (e i).2
  refine rational_cone d Q diag ker v (fun _ => half_independent _ _ _) ?_ ?_ ?_ ?_ ?_
  · intro i j h
    apply e.injective
    exact Q.triangle_injective diag ((hull i).symm.trans (h.trans (hull j)))
  · intro i j
    rw [hull,hull]
    exact Q.triangle_contact diag _ _
  · intro x
    rw [Q.triangle_skin diag x]
    constructor
    · rintro ⟨j,hj⟩
      exact ⟨e.symm j,by rw [hull,e.apply_symm_apply]; exact hj⟩
    · rintro ⟨i,hi⟩
      rw [hull] at hi
      exact ⟨e i,hi⟩
  · intro S
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(e i).1,(e i).2,hull i⟩
    · rintro ⟨f,b,rfl⟩
      refine ⟨e.symm (f,b),?_⟩
      rw [hull,e.apply_symm_apply]
      rfl
  · exact fun r i j => half_rational Q r _ _ _ j

theorem start_convex (d : Domain K) (cv : Convex ℝ K) (Q : Grid K F q)
    (diag : Fin F → Bool) :
    ∃ tri : Compatible Q diag (2*F), Q.Rational → tri.Rational :=
  start_kernel d (convex_kernel d cv) Q diag

/-- The triangulation obligation is now confined to the case without an
    open set of strict visibility centers. -/
def StartOutsideKernel : Prop :=
  ∀ {K : Set X} {F q : ℕ}, Domain K → ¬ HasKernel K → ∀ Q : Grid K F q,
    ∃ diag T, ∃ tri : Compatible Q diag T, Q.Rational → tri.Rational

theorem start_of_remainder (rest : StartOutsideKernel) : Start := by
  intro K F q d Q
  by_cases h : HasKernel K
  · exact ⟨fun _ => false,2*F,start_kernel d h Q _⟩
  · exact rest d h Q

theorem reduction (rest : StartOutsideKernel) (build : Construct) : TheoremOne :=
  reduce_to_construction (start_of_remainder rest) build

/-- Only the tetrahedron count used in this implication is unconditional. -/
theorem kernel_bound_of_construct (build : Construct) (d : Domain K) (k : HasKernel K)
    (Q : Grid K F q) (h : Conditions Q) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (Q.Rational → M.Rational) ∧
      M.H ≤ 1469736*F+80276 := by
  obtain ⟨tri,r⟩ := start_kernel d k Q (fun _ => false)
  obtain ⟨M,ex,rat,b,_⟩ := on_triangulation build d Q h tri
  exact ⟨M,ex,fun hq => rat hq (r hq),by omega⟩

theorem forty_of_construct (build : Construct) (d : Domain K) (cv : Convex ℝ K)
    (Q : Grid K F q) (h : Conditions Q) (small : F ≤ 40) :
    ∃ M : Output Q, ExactBoundary Q M ∧ M.H ≤ 58869716 := by
  obtain ⟨M,x,_,bound⟩ := kernel_bound_of_construct build d (convex_kernel d cv) Q h
  exact ⟨M,x,by omega⟩

#print axioms start_kernel
#print axioms start_convex
#print axioms start_of_remainder
#print axioms reduction
#print axioms kernel_bound_of_construct
#print axioms forty_of_construct

end PolyHex.Prescribed
