import LocalToGlobal
import Cone
import Rational
import Mathlib.Analysis.Convex.Between

/-!
# Nondegenerate boundary triangles and rational centers

The construction uses either diagonal independently on each quadrilateral.
The proof of nondegeneracy uses extremality of the three chosen corners.
-/

namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q : ℕ}

theorem Quad.three (g : Quad) (a b c : Fin 4) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) :
    AffineIndependent ℝ ![g.v a,g.v b,g.v c] := by
  have between (i j k : Fin 4) (h : Wbtw ℝ (g.v i) (g.v j) (g.v k)) :
      i = j ∨ k = j := by
    have endpt := (mem_extremePoints_iff_forall_segment.mp (g.corners j)).2
      _ (g.corners i).1 _ (g.corners k).1 h.mem_segment
    exact endpt.imp (fun e => g.inj e) (fun e => g.inj e)
  apply affineIndependent_iff_not_collinear_set.mpr
  intro h
  rcases h.wbtw_or_wbtw_or_wbtw with h|h|h
  · exact (between _ _ _ h).elim ab bc.symm
  · exact (between _ _ _ h).elim bc ca.symm
  · exact (between _ _ _ h).elim ca ab.symm

def halfTriple (g : Quad) (d b : Bool) : Fin 3 → X :=
  let i : Fin 4 := if d then 1 else 0
  let j : Fin 4 := if b then i+3 else i+1
  ![g.v i, g.v j, g.v (i+2)]

theorem half_independent (g : Quad) (d b : Bool) :
    AffineIndependent ℝ (halfTriple g d b) := by
  cases d <;> cases b <;> apply g.three <;> decide

theorem half_hull (g : Quad) (d b : Bool) :
    convexHull ℝ (range (halfTriple g d b)) = halfQuad g d b := by
  unfold halfQuad halfTriple
  apply congrArg (convexHull ℝ)
  ext x
  simp only [mem_range, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false, mem_insert_iff,
    mem_singleton_iff,Matrix.cons_val_zero,Matrix.cons_val_succ,eq_comm]

theorem half_rational (Q : Grid K F q) (rat : Q.Rational) (f : Fin F)
    (d b : Bool) (j : Fin 3) : RationalPoint (halfTriple (Q.quad f) d b j) := by
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j with e|e|e <;>
    subst j <;> exact rat f _

def HasKernel (K : Set X) : Prop :=
  ∃ W : Set X, IsOpen W ∧ W.Nonempty ∧ W ⊆ K ∧ ∀ z ∈ W, Cone.Visible K z

theorem convex_kernel (d : Domain K) (cv : Convex ℝ K) : HasKernel K := by
  have hi : (interior K).Nonempty := Nonempty.of_closure (d.solid.symm ▸ d.connected.nonempty)
  refine ⟨interior K,isOpen_interior,hi,interior_subset,?_⟩
  intro z hz y hy t ht
  rcases ht.1.eq_or_lt with e|pos
  · rw [← e,sub_zero,one_smul,zero_smul,add_zero]
    exact hz
  · exact cv.openSegment_interior_self_subset_interior hz hy
      ⟨1-t,t,sub_pos.mpr ht.2,pos,sub_add_cancel _ _,rfl⟩

noncomputable def triangleNumbering (F : ℕ) : Fin (2*F) ≃ Fin F × Bool :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    Nat.mul_comm])).symm

#print axioms Quad.three
#print axioms half_independent
#print axioms half_hull
#print axioms half_rational
#print axioms convex_kernel
#print axioms triangleNumbering

end PolyHex.Prescribed
