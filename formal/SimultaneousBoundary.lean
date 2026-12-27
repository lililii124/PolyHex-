import PrescribedBoundary
import RationalSlide
import HomologyTheorem

/-!
# Rational output and the size bound on the same mesh

Even a real triangulation of a rational input suffices. The rationalized
triangulation has the very same number of tetrahedra and the prescribed
diagonals. The second corollary uses an explicit singular homology quotient.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem construct_joint (d : Domain K) (h : Conditions Q) (t : Compatible Q diag T) :
    ∃ M : Output Q, M.H ≤ 385568 * T ∧ (Q.Rational → M.Rational) := by
  by_cases hq : Q.Rational
  · obtain ⟨w,hw⟩ := t.rational_same_size d hq
    obtain ⟨G,num,rat⟩ := construct d h w
    exact ⟨G,num,fun _ => rat hw⟩
  · obtain ⟨G,num,_⟩ := construct d h t
    exact ⟨G,num,fun h => (hq h).elim⟩

theorem homology_boundary : HomologyTheorem :=
  homology_theorem_iff.mpr prescribed_boundary

#print axioms construct_joint
#print axioms homology_boundary
end PolyHex.Prescribed
