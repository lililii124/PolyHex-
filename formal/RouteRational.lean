import RoutedReduction
import Rational
import BoundaryTriangles

/-!
# Simultaneous rational weights on actual routes

One selected edge at each end carries the diagonal weights of its
quadrilateral. At a common vertex, scale the second list by the ratio
of two positive rational numbers. All remaining points get weight one.
Every vertex of every intervening tetrahedron can use the same rule.
-/
namespace PolyHex.Prescribed
open Set Cubical
open PolyHex.Rational (Scalar Coords)
variable {K : Set X} {F q U T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

theorem Compatible.Rational.grid {t : Compatible Q diag T} (ht : t.Rational) :
    Q.Rational := by
  intro f j
  have mem : ∃ b, (Q.quad f).v j ∈ halfQuad (Q.quad f) (diag f) b := by
    have h : (Q.quad f).v j ∈ (Q.quad f).body := ((Q.quad f).corners j).1
    rw [← halfQuad_union _ (diag f)] at h
    exact h.elim (fun l => ⟨false,l⟩) (fun r => ⟨true,r⟩)
  obtain ⟨b,hb⟩ := mem
  obtain ⟨⟨i,fac⟩,_⟩ := (t.skin _).mpr ⟨f,b,rfl⟩
  have ex := inter_extremePoints_subset_extremePoints_of_subset
    (halfQuad_subset _ _ _) ⟨hb,(Q.quad f).corners j⟩
  obtain ⟨k,hk⟩ := extremePoints_convexHull_subset
    (fac.1.2.2.2.extremePoints_subset_extremePoints ex)
  exact hk ▸ ht i k

theorem Grid.Rational.pyramid {z : X} (hq : Q.Rational) (hz : RationalPoint z)
    (f : Fin F) (j : Fin 5) : RationalPoint (Q.pyramid f z j) := by
  fin_cases j
  · exact hq f 0
  · exact hq f 1
  · exact hq f 2
  · exact hq f 3
  · exact hz

namespace Grid.Selection
variable (s : Q.Selection)

private theorem edge_data (f : Fin F) (a : X) (hq : Q.Rational) (ha : RationalPoint a)
    (ind : AffineIndependent ℝ (Frame.framePart (Q.pyramid f a))) :
    ∃ w : X → ℝ, (∀ x, 0 < w x) ∧ Coords w ∧
      ∀ u : X → ℝ, (∀ x, 0 < u x) → ∀ r : ℝ, 0 < r →
        (∀ x ∈ s.vertices f, u x = r * w x) → s.Fits f a u := by
  classical
  obtain ⟨v,hv⟩ := Frame.diagonal_weights (q := Q.pyramid f a) (Q.quad f).diagonals
  have rv := PolyHex.Rational.diagonal_weights ind (hq.pyramid ha f) hv
  let w := fun x => if x = (Q.quad f).v (s.pick f) then v (s.pick f) else v (s.pick f+1)
  refine ⟨w,fun x => ?_,fun x => ?_,?_⟩
  · unfold w
    split <;> exact hv.positive _
  · unfold w
    split <;> exact rv _
  intro u hu r hr agree
  have chart := (Frame.pyramid _ _ Frame.referencePyramid_independent ind
    Frame.referencePyramid_diagonals hv (u a / r) (div_pos (hu a) hr)).rescaled r hr
  refine ⟨_,_,chart,(chart.denominators 4).trans (mul_div_cancel₀ _ hr.ne'),?_⟩
  intro j hj
  have atj : Frame.apexWeight v (u a / r) j.castSucc = v j := by fin_cases j <;> rfl
  have mem : (Q.quad f).v j ∈ s.vertices f := hj.imp (congrArg _) (congrArg _)
  rw [chart.denominators,atj,agree _ mem]
  rcases hj with rfl|rfl
  · rw [show w ((Q.quad f).v (s.pick f)) = _ from if_pos rfl]
  · have ne : (Q.quad f).v (s.pick f + 1) ≠ (Q.quad f).v (s.pick f) :=
      fun eq => (by decide : ∀ i : Fin 4, i+1 ≠ i) _ ((Q.quad f).inj eq)
    rw [show w ((Q.quad f).v (s.pick f+1)) = _ from if_neg ne]

theorem synchronize_rational {f g : Fin F} (ne : f ≠ g) (a b : X)
    (hq : Q.Rational) (ha : RationalPoint a) (hb : RationalPoint b)
    (ia : AffineIndependent ℝ (Frame.framePart (Q.pyramid f a)))
    (ib : AffineIndependent ℝ (Frame.framePart (Q.pyramid g b))) :
    ∃ u : X → ℝ, (∀ x, 0 < u x) ∧ Coords u ∧ s.Fits f a u ∧ s.Fits g b u := by
  classical
  obtain ⟨v,pv,rv,left⟩ := s.edge_data f a hq ha ia
  obtain ⟨w,pw,rw',right⟩ := s.edge_data g b hq hb ib
  have scale : ∃ r, 0 < r ∧ Scalar r ∧
      ∀ x ∈ s.vertices f ∩ s.vertices g, v x = r * w x := by
    by_cases hit : (s.vertices f ∩ s.vertices g).Nonempty
    · obtain ⟨x,hx⟩ := hit
      refine ⟨v x / w x,div_pos (pv x) (pw x),(rv x).div (rw' x),?_⟩
      intro y hy
      rw [(s.selected_intersection ne).2 hy hx,div_mul_cancel₀ _ (pw x).ne']
    · exact ⟨1,one_pos,Scalar.one,fun x hx => (hit ⟨x,hx⟩).elim⟩
  obtain ⟨r,pr,rr,joint⟩ := scale
  let u := fun x => if x ∈ s.vertices f then v x else if x ∈ s.vertices g then r * w x else 1
  have pos (x) : 0 < u x := by
    unfold u
    split
    · exact pv x
    · split
      · exact mul_pos pr (pw x)
      · exact one_pos
  refine ⟨u,pos,?_,left u pos 1 one_pos ?_,right u pos r pr ?_⟩
  · intro x
    unfold u
    split
    · exact rv x
    · split
      · exact rr.mul (rw' x)
      · exact Scalar.one
  · intro x hx
    rw [one_mul]
    exact if_pos hx
  · intro x hx
    by_cases h : x ∈ s.vertices f
    · exact (if_pos h).trans (joint x ⟨h,hx⟩)
    · exact (if_neg h).trans (if_pos hx)

#print axioms synchronize_rational
end Grid.Selection

namespace Peaks.Retained
variable {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z}
  {s : Q.Selection} {R : p.Retained s}

def RouteFrames.Rational (A : R.RouteFrames) : Prop :=
  ∀ P x, Scalar (A.weight P x)

theorem rational_frames (R : p.Retained s) (hq : Q.Rational) :
    ∃ A : R.RouteFrames, A.Rational := by
  have each (P : R.track.Paths) : ∃ u : X → ℝ, (∀ x, 0 < u x) ∧ Coords u ∧
      ∀ f, R.track.path (R.leaf f) = P → s.Fits f (z f) u := by
    obtain ⟨f,g,ne,pair⟩ := R.path_pair P
    obtain ⟨u,pos,rat,left,right⟩ := s.synchronize_rational ne _ _ hq
      (p.rational f (mem_univ _)) (p.rational g (mem_univ _))
      (p.frame_independent (mem_univ _)) (p.frame_independent (mem_univ _))
    refine ⟨u,pos,rat,fun i h => ?_⟩
    rcases (pair i).mp h with rfl|rfl
    · exact left
    · exact right
  choose w pos rat fit using each
  refine ⟨⟨w,pos,fun f => fit _ f rfl,?_⟩,rat⟩
  intro P v hv
  exact Frame.from_reference_tetra v hv (fun i => w P (v i)) (fun i => pos P (v i))

#print axioms RouteFrames.Rational
#print axioms rational_frames
end Peaks.Retained

/-- Choose rational frames on the same prepared geometry, keeping the
retained paths, central splits, markings and boundary-edge selection. -/
theorem Routed.reframe {t : Compatible Q diag T} (B : Routed t) (hq : Q.Rational) :
    ∃ A : B.routes.RouteFrames, A.Rational ∧ Nonempty (B.marks.Openings A) := by
  obtain ⟨A,rat⟩ := B.routes.rational_frames hq
  exact ⟨A,rat,B.marks.openings_exist A⟩

theorem routed_rational (d : Domain K) (h : Conditions Q) (t : Compatible Q diag T)
    (ht : t.Rational) : ∃ B : Routed t, B.frames.Rational ∧ B.r.Rational := by
  obtain ⟨B⟩ := routed_of_compatible d h t
  obtain ⟨A,rat,⟨O⟩⟩ := B.reframe ht.grid
  exact ⟨⟨B.domain,B.marking,B.selection,B.U,B.r,B.rational,B.size,B.apex,B.peaks,
    B.routes,B.marks,A,O⟩,rat,B.rational ht.grid ht⟩

#print axioms Compatible.Rational.grid
#print axioms Grid.Rational.pyramid
#print axioms Routed.reframe
#print axioms routed_rational
end PolyHex.Prescribed
