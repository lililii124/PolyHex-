import Frame

/-!
# Reorienting the reference square pyramid

A quarter turn and a reflection in homogeneous coordinates realize all
eight orders of the base, without moving the apex or changing the last
coordinate. Thus the same physical vertex keeps its prescribed weight.
-/
namespace PolyHex.Frame
open Projection (X H)
open RealWeights (lift)

/-- Start with the edge i to i+1. A true flag reverses its direction
    and the cyclic order of the base. -/
def orient (i : Four) (b : Bool) : Five → Five :=
  if b then ![(i+1).castSucc,i.castSucc,(i+3).castSucc,(i+2).castSucc,4]
  else ![i.castSucc,(i+1).castSucc,(i+2).castSucc,(i+3).castSucc,4]

theorem orient_zero (i : Four) (b : Bool) :
    orient i b 0 = (if b then i+1 else i).castSucc := by cases b <;> rfl

theorem orient_one (i : Four) (b : Bool) :
    orient i b 1 = (if b then i else i+1).castSucc := by cases b <;> rfl

theorem orient_apex (i : Four) (b : Bool) : orient i b 4 = 4 := by cases b <;> rfl

theorem orient_bijective (i : Four) (b : Bool) : Function.Bijective (orient i b) := by
  apply Finite.injective_iff_bijective.mp
  intro j k
  exact (by decide : ∀ i b, ∀ j k, orient i b j = orient i b k → j = k) i b j k

noncomputable section

private def quarter : H ≃ₗ[ℝ] H where
  toFun x := ![-x 1,x 0,x 2,x 3]
  invFun x := ![x 1,-x 0,x 2,x 3]
  left_inv := by
    intro x
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro x
    funext i
    fin_cases i <;> simp
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' := by
    intro a x
    funext i
    fin_cases i <;> simp

private def reflect : H ≃ₗ[ℝ] H where
  toFun x := ![-x 0,x 1,x 2,x 3]
  invFun x := ![-x 0,x 1,x 2,x 3]
  left_inv := by
    intro x
    funext i
    fin_cases i <;> simp
  right_inv := by
    intro x
    funext i
    fin_cases i <;> simp
  map_add' := by
    intro x y
    funext i
    fin_cases i <;> simp [add_comm]
  map_smul' := by
    intro a x
    funext i
    fin_cases i <;> simp

private theorem quarter_apply (x : H) : quarter x = ![-x 1,x 0,x 2,x 3] := rfl

private theorem reflect_apply (x : H) : reflect x = ![-x 0,x 1,x 2,x 3] := rfl

private theorem lift_form (x : X) : lift x = ![x 0,x 1,x 2,1] := by
  funext i
  refine Fin.lastCases (RealWeights.lift_last x) (fun j => ?_) i
  rw [RealWeights.lift_coord]
  fin_cases j <;> rfl

private theorem quarter_vertex (j : Five) :
    quarter (lift (referencePyramid j)) = lift (referencePyramid (orient 1 false j)) := by
  rw [quarter_apply,lift_form,lift_form]
  fin_cases j <;> norm_num [referencePyramid,orient] <;> rfl

private theorem reflect_vertex (j : Five) :
    reflect (lift (referencePyramid j)) = lift (referencePyramid (orient 0 true j)) := by
  rw [reflect_apply,lift_form,lift_form]
  fin_cases j <;> norm_num [referencePyramid,orient] <;> rfl

private def Symmetry (i : Four) (b : Bool) : Prop :=
  ∃ A : H ≃ₗ[ℝ] H, ∀ j, A (lift (referencePyramid j)) =
    lift (referencePyramid (orient i b j))

private theorem rotate_more (i : Four) (h : Symmetry i false) : Symmetry (i+1) false := by
  obtain ⟨A,hA⟩ := h
  have step : ∀ k j, orient 1 false (orient k false j) = orient (k+1) false j := by decide
  refine ⟨A.trans quarter,fun j => ?_⟩
  rw [LinearEquiv.trans_apply,hA,quarter_vertex,step]

private theorem symmetry (i : Four) (b : Bool) : Symmetry i b := by
  have rotation : Symmetry i false := by
    have first : Symmetry 1 false := ⟨quarter,quarter_vertex⟩
    have second : Symmetry 2 false := rotate_more 1 first
    have third : Symmetry 3 false := rotate_more 2 second
    fin_cases i
    · exact rotate_more 3 third
    · exact first
    · exact second
    · exact third
  cases b
  · exact rotation
  · obtain ⟨A,hA⟩ := rotation
    have step : ∀ k j, orient k false (orient 0 true j) = orient k true j := by decide
    refine ⟨reflect.trans A,fun j => ?_⟩
    rw [LinearEquiv.trans_apply,reflect_vertex,hA,step]

/-- Reindex a fitted pyramid by any oriented base edge. The original
    denominator is retained at each of the five physical image points. -/
theorem reindex_pyramid {e : H ≃ₗ[ℝ] H} {p : Five → X} {w : Five → ℝ}
    (h : Realizes e.toLinearMap referencePyramid p w) (i : Four) (b : Bool) :
    ∃ E : H ≃ₗ[ℝ] H, Realizes E.toLinearMap referencePyramid
      (p ∘ orient i b) (w ∘ orient i b) := by
  obtain ⟨A,hA⟩ := symmetry i b
  refine ⟨A.trans e,realizes_of_equiv _ _ _ _ (fun j => h.weights (orient i b j)) ?_⟩
  intro j
  rw [LinearEquiv.trans_apply,hA]
  exact h.homogeneous _

#print axioms orient
#print axioms orient_zero
#print axioms orient_one
#print axioms orient_apex
#print axioms orient_bijective
#print axioms reindex_pyramid

end
end PolyHex.Frame
