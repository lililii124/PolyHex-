import CoarseFill
import DualConnectivity

/-!
# Reduction of Theorem 1 to filling the prepared regions

The input count T is that of any compatible tetrahedralization. A
coarse region can be a pyramid or one of the tetrahedra outside all
base cones. The budget k below is per region and must be uniform in
the geometry and in the choices of diagonals.
-/

namespace PolyHex.Prescribed
open Set Cubical

def FillCoarse (k : ℕ) : Prop :=
  ∀ {K : Set X} {F q U : ℕ}, Domain K → ∀ Q : Grid K F q, F % 2 = 0 →
    Marking Q → Q.Selection → ∀ {diag} (r : Compatible Q diag U)
      {z : Fin F → X} (p : Peaks r univ z), Nonempty (p.Blocks k)

variable {K : Set X} {F q T k : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem coarse_partition (d : Domain K) (t : Compatible Q diag T) :
    ∃ U, ∃ r : Compatible Q diag U, ∃ z, ∃ p : Peaks r univ z,
      (Q.Rational → t.Rational → r.Rational) ∧
      Nat.card p.Leftover ≤ 8*T ∧ Nat.card p.Index ≤ 8*T+F ∧ Nat.card p.Index ≤ 10*T ∧
      (∀ i j, Relation.ReflTransGen p.Adjacent i j) := by
  obtain ⟨U,r,z,p,rat,num,_⟩ := prepare d t
  have used := p.leftover_count
  have total := p.region_count
  have b := t.face_bound
  exact ⟨U,r,z,p,rat,by omega,by omega,by omega,p.dual_connected d⟩

/-- The count and the exact boundary are derived from the local data. -/
theorem from_coarse (fill : FillCoarse k) (d : Domain K) (h : Conditions Q)
    (t : Compatible Q diag T) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (Q.Rational → t.Rational → M.Rational) ∧
      M.H ≤ (10*k)*T := by
  obtain ⟨even,⟨mark⟩⟩ := (conditions_iff_marks d Q).mp h
  obtain ⟨sel⟩ := Q.selection_exists
  obtain ⟨_,r,z,p,rat,_,_,size,_⟩ := coarse_partition d t
  obtain ⟨blocks⟩ := fill d Q even mark sel r p
  obtain ⟨M,bd,mrat,num⟩ := blocks.complete d
  refine ⟨M,bd,fun rq rt => mrat rq (rat rq rt),?_⟩
  exact num.trans ((Nat.mul_le_mul_right k size).trans (le_of_eq (by ring)))

/-- A sufficient remaining construction. No triangulation, shell,
    coarse decomposition or connectivity hypothesis is left here. -/
theorem of_coarse (fill : FillCoarse k) : TheoremOne := by
  refine remaining.mpr ⟨?_,?_,10*k,?_⟩
  · intro K F q d Q h
    obtain ⟨_,t,_⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨M,_⟩ := from_coarse fill d h t
    exact ⟨M⟩
  · intro K F q d Q h rat
    obtain ⟨_,t,rt⟩ := fixed_boundary d Q (fun _ => false)
    obtain ⟨M,_,mr,_⟩ := from_coarse fill d h t
    exact ⟨M,mr rat (rt rat)⟩
  · intro K F q T d Q h diag ht
    obtain ⟨t⟩ := ht
    obtain ⟨M,_,_,bound⟩ := from_coarse fill d h t
    exact ⟨M,bound⟩

#print axioms FillCoarse
#print axioms coarse_partition
#print axioms from_coarse
#print axioms of_coarse

end PolyHex.Prescribed
