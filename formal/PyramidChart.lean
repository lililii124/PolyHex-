import OpeningChart
import RoutePieces
import RouteMarks
import RouteFrames
import PyramidSymmetry

/-!
# Put the prescribed base mark in the first slot

A square symmetry preserves the fitted homogeneous denominator at each
physical vertex. The same reindexed chart maps the complete pyramid
and restricts to the standard ordered face 014 on its chosen side.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

open Frame (referencePyramid orient)
namespace Retained.RouteMarks
variable {R : p.Retained s} (M : R.RouteMarks) (A : R.RouteFrames)

private theorem base_slot (Q : Grid K F q) (f : Fin F) (z : X) (j : Fin 4) :
    Q.pyramid f z j.castSucc = (Q.quad f).v j := by
  fin_cases j <;> rfl

theorem pyramid_body (f : Fin F) (z : X) (i : Fin 4) (b : Bool) :
    convexHull ℝ (range (Q.pyramid f z ∘ orient i b)) = peak z (Q.quad f).body := by
  have e : range (Q.pyramid f z ∘ orient i b) = insert z (range (Q.quad f).v) := by
    rw [range_comp,(Frame.orient_bijective i b).surjective.range_eq,image_univ]
    ext x
    constructor
    · rintro ⟨j,rfl⟩
      refine Fin.lastCases (motive := fun j => Q.pyramid f z j ∈ insert z (range (Q.quad f).v))
        (mem_insert _ _) (fun k => Or.inr ⟨k,(base_slot Q f z k).symm⟩) j
    · rintro (rfl|⟨k,rfl⟩)
      · exact ⟨4,rfl⟩
      · exact ⟨_,base_slot Q f _ k⟩
  rw [e,peak,Quad.body,PyramidFaces.insert_hull]

theorem ordered_side (p : Peaks r univ z) (f : Fin F) (i : Fin 4) (b : Bool) :
    let q := Q.pyramid f (z f) ∘ orient i b
    AffineIndependent ℝ ![q 0,q 1,q 4] ∧ Tri ![q 0,q 1,q 4] = p.side f i := by
  let order : Fin 3 → Fin 3 := if b then ![2,1,0] else ![1,2,0]
  have bij : Function.Bijective order := by
    apply Finite.injective_iff_bijective.mp
    have t : ∀ j k, order j = order k → j = k := by
      unfold order
      cases b <;> decide
    exact fun _ _ => t _ _
  let u := ![z f,(Q.quad f).v i,(Q.quad f).v (i+1)]
  let q' := Q.pyramid f (z f) ∘ orient i b
  have eq : ![q' 0,q' 1,q' 4] = u ∘ order := by
    simp only [q',Function.comp_apply,Frame.orient_zero,Frame.orient_one,
      Frame.orient_apex,base_slot]
    funext j
    cases b <;> fin_cases j <;> rfl
  change AffineIndependent ℝ ![q' 0,q' 1,q' 4] ∧ Tri ![q' 0,q' 1,q' 4] = _
  rw [eq]
  refine ⟨(p.side_independent (mem_univ f) i).comp_embedding
    (⟨order,bij.injective⟩ : Fin 3 ↪ Fin 3),?_⟩
  rw [Tri,range_comp,bij.surjective.range_eq,image_univ]
  exact p.side_hull f i

theorem pyramid_chart (f : Fin F) :
    ∃ C : OpeningChart (R.face (R.leaf f)) (M.mark (R.leaf f)).val
          (A.weight (R.track.path (R.leaf f))),
      C.ref = ![referencePyramid 0,referencePyramid 1,referencePyramid 4] ∧
      Projection.F C.e.toLinearMap '' convexHull ℝ (range referencePyramid) =
        p.piece R.split (R.owner (R.leaf f)) ∧
      ∃ (b : Bool) (w : Fin 5 → ℝ), Frame.Realizes C.e.toLinearMap referencePyramid
        (Q.pyramid f (z f) ∘ orient (s.pick f) b) w := by
  let i := s.pick f
  let u := A.weight (R.track.path (R.leaf f))
  let y := Q.pyramid f (z f)
  obtain ⟨e,w,h,ap,base⟩ := A.ends f
  have start : ∃ b : Bool, y (orient i b 0) = (M.mark (R.leaf f)).val := by
    rcases M.base_corner f with a|a
    · exact ⟨false,(base_slot _ _ _ i).trans a.symm⟩
    · exact ⟨true,(base_slot _ _ _ (i+1)).trans a.symm⟩
  obtain ⟨b,hb⟩ := start
  obtain ⟨E,H⟩ := Frame.reindex_pyramid h i b
  let t := y ∘ orient i b
  have side := ordered_side p f i b
  have hull : Tri ![t 0,t 1,t 4] = R.face (R.leaf f) :=
    side.2.trans (R.face_leaf f).symm
  have value (j : Fin 4) (hj : j = i ∨ j = i+1) : w j.castSucc = u (y j.castSucc) := by
    rw [show y j.castSucc = (Q.quad f).v j from base_slot _ _ _ j]
    exact (h.denominators j.castSucc).symm.trans (base j hj)
  have denom (k : Fin 3) :
      Projection.D E.toLinearMap (![referencePyramid 0,referencePyramid 1,referencePyramid 4] k) =
        u (![t 0,t 1,t 4] k) := by
    fin_cases k
    · refine (H.denominators 0).trans ?_
      change w (orient i b 0) = u (y (orient i b 0))
      rw [Frame.orient_zero]
      exact value _ (by split <;> simp)
    · refine (H.denominators 1).trans ?_
      change w (orient i b 1) = u (y (orient i b 1))
      rw [Frame.orient_one]
      exact value _ (by split <;> simp)
    · refine (H.denominators 4).trans ?_
      change w (orient i b 4) = u (y (orient i b 4))
      rw [Frame.orient_apex]
      exact (h.denominators 4).symm.trans ap
  refine ⟨⟨E,_,_,side.1,hull,hb,?_,denom,fun _ => A.positive _ _⟩,rfl,?_,b,_,H⟩
  · intro j
    fin_cases j
    · exact H.vertices 0
    · exact H.vertices 1
    · exact H.vertices 4
  · rw [R.owner_leaf,p.peak_piece]
    exact H.hull.trans (pyramid_body f (z f) i b)

#print axioms pyramid_body
#print axioms ordered_side
#print axioms pyramid_chart

end Retained.RouteMarks
end PolyHex.Prescribed.Peaks
