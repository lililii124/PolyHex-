import TetPotential
import DualConnectivity

/-! Propagation through just the tetrahedra incident at a point. -/
namespace PolyHex.Topp
open Cubical Prescribed Set
variable {n : ℕ} {K : Set X} (C : TetCover n K)

theorem smallerKernel {A : Set X} {x : X}
    (loc : LocalKernel K x) (sub : A ⊆ K)
    (openA : ∃ D, IsOpen D ∧ x ∈ D ∧ D ∩ K ⊆ A) : LocalKernel A x := by
  obtain ⟨U,W,u,xu,w,xw,vis⟩ := loc
  obtain ⟨D,op,xd,da⟩ := openA
  obtain ⟨r,pos,h⟩ := Metric.isOpen_iff.mp op x xd
  have cv := (normSeminorm ℝ X).convex_ball x r
  rw [ball_normSeminorm] at cv
  refine ⟨U ∩ Metric.ball x r,W ∩ Metric.ball x r,u.inter Metric.isOpen_ball,
    ⟨xu,Metric.mem_ball_self pos⟩,w.inter Metric.isOpen_ball,?_,?_⟩
  · rw [mem_closure_iff]
    intro G og xg
    obtain ⟨z,⟨zg,zb⟩,zw⟩ := (mem_closure_iff.mp xw) _ (og.inter Metric.isOpen_ball)
      ⟨xg,Metric.mem_ball_self pos⟩
    exact ⟨z,zg,zw,zb⟩
  · rintro y ⟨⟨yu,yb⟩,ya⟩ z ⟨zw,zb⟩ t ht
    exact da ⟨h (cv.segment_subset yb zb ht),vis y ⟨yu,sub ya⟩ z zw ht⟩

theorem incidentAgreement {x : X} (loc : LocalKernel K x)
    (P : Fin n → Prop)
    (step : ∀ i j, x ∈ Tet (C.v i) → x ∈ Tet (C.v j) → i ≠ j →
      ¬ Collinear ℝ (Tet (C.v i) ∩ Tet (C.v j)) → P i → P j)
    (i j) (hi : x ∈ Tet (C.v i)) (hj : x ∈ Tet (C.v j)) : P i ↔ P j := by
  let J := {k : Fin n // x ∈ Tet (C.v k)}
  let S := ⋃ k : J, Tet (C.v k.val)
  let D := (⋃ k : {k : Fin n // x ∉ Tet (C.v k)}, Tet (C.v k.val))ᶜ
  have cl (k : Fin n) : IsClosed (Tet (C.v k)) := (finite_range _).isCompact_convexHull.isClosed
  have sub : S ⊆ K := by
    intro u hu
    obtain ⟨k,hk⟩ := mem_iUnion.mp hu
    exact (contains C u).mpr ⟨k.val,hk⟩
  have small : LocalKernel S x := by
    apply smallerKernel loc sub
    have op : IsOpen D := (isClosed_iUnion_of_finite
      (fun k : {k : Fin n // x ∉ Tet (C.v k)} => cl k.val)).isOpen_compl
    refine ⟨D,op,?_,?_⟩
    · intro hx
      obtain ⟨k,hk⟩ := mem_iUnion.mp hx
      exact k.property hk
    · rintro u ⟨ud,uk⟩
      obtain ⟨k,hk⟩ := (contains C u).mp uk
      by_cases h : x ∈ Tet (C.v k)
      · exact mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩
      exact (ud (mem_iUnion.mpr ⟨⟨k,h⟩,hk⟩)).elim
  exact local_colors (fun k : J => Tet (C.v k.val)) (fun k => cl k.val)
    (fun _ => convex_convexHull ℝ _) (fun k => ⟨_,CenterSplit.center_mem (C.rank k.val)⟩)
    (fun _ => mem_iUnion) (fun k => P k.val)
    (fun k l pk nl => by
      by_contra big
      exact nl (step k.val l.val k.property l.property (fun e => nl (Eq.mp (congrArg P e) pk)) big pk))
    small ⟨i,hi⟩ ⟨j,hj⟩ hi hj

#print axioms incidentAgreement
end PolyHex.Topp
