import RimHeight
import PerturbHeight
import VisibleLower
import PlanarReduction

/-!
# Tetrahedralization with the prescribed boundary

All planar sectors are solved by lower supports on a finite set. Replacing
a closed star removes an extra boundary vertex. The initial arrangement
and induction give exactly the two prescribed triangles per quadrilateral.
This construction is independent of the parity conditions.
-/
namespace PolyHex.Prescribed
open Cubical Set

namespace PlanarFan
variable {I : Type} (P : PlanarFan I)

/-- Enumerate a finite collection of visible lower triangles. -/
theorem solve_height {h : X → ℝ} (g : P.Guard h) (gen : Generic P.tips h) :
    Nonempty P.Solution := by
  letI := (P.chosen_finite h).to_subtype
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin ↥(P.chosen h)
  let w := fun j => (e.symm j).val
  have chosen' (j) : w j ∈ P.chosen h := (e.symm j).property
  have key (t : Fin 3 → X) (ht : t ∈ P.chosen h) : w (e ⟨t,ht⟩) = t := by
    unfold w
    rw [e.symm_apply_apply]
  refine ⟨⟨n,w,?_,?_,?_,fun i j => P.chosen_contact gen (chosen' i) (chosen' j),?_⟩⟩
  · intro i
    obtain ⟨_,lo,_⟩ := chosen' i
    exact lo.1
  · intro x
    rw [P.chosen_cover g gen]
    constructor
    · rintro ⟨t,ht,hx⟩
      exact ⟨e ⟨t,ht⟩,by rw [key]; exact hx⟩
    · rintro ⟨j,hx⟩
      exact ⟨w j,chosen' j,hx⟩
  · intro i
    obtain ⟨_,lo,_⟩ := chosen' i
    exact lo.2.1.trans P.tips_sub
  · intro k ne
    obtain ⟨t,ht,r⟩ := P.chosen_rim g gen k ne
    exact ⟨e ⟨t,ht⟩,by rw [key]; exact r⟩

theorem solve [Finite I] : Nonempty P.Solution := by
  obtain ⟨h,g⟩ := P.guards
  obtain ⟨_,g',gen⟩ := P.perturb h g
  exact P.solve_height g' gen

end PlanarFan

theorem planar_removal : PlanarRemoval := fun P => P.solve

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem Refined.delete (t : Refined Q diag T) (d : Domain K) {v} (hv : v ∈ t.Extra) :
    t.Drops v := t.remove_extra d planar_removal hv

theorem Refined.finish (t : Refined Q diag T) (d : Domain K) :
    ∃ U, ∃ r : Compatible Q diag U, t.Rational → r.Rational := by
  apply Refined.terminate d _ t
  rintro U u ⟨v,hv⟩
  exact ⟨v,hv,u.delete d hv⟩

/-- For all domains, including those without an open visibility kernel,
    every diagonal assignment admits an exact compatible triangulation. -/
theorem fixed_boundary (d : Domain K) (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ T, ∃ r : Compatible Q diag T, Q.Rational → r.Rational := by
  obtain ⟨_,t,rat⟩ := initial d Q diag
  obtain ⟨_,r,s⟩ := t.finish d
  exact ⟨_,r,s ∘ rat⟩

theorem start_all : Start := by
  intro K F q d Q
  exact ⟨fun _ => false,fixed_boundary d Q _⟩

theorem start_remaining : StartOutsideKernel := by
  intro K F q d _ Q
  exact start_all d Q

theorem of_construction (build : Construct) : TheoremOne :=
  reduce_to_construction start_all build

theorem of_local {a b k : ℕ} (build : LocalConstruction a b k) : TheoremOne :=
  reduce_local start_remaining build

#print axioms PlanarFan.solve_height
#print axioms PlanarFan.solve
#print axioms planar_removal
#print axioms Refined.delete
#print axioms Refined.finish
#print axioms fixed_boundary
#print axioms start_all
#print axioms start_remaining
#print axioms of_construction
#print axioms of_local

end PolyHex.Prescribed
