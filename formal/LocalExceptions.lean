import InsertGrid
import BoundaryApex
import InitialGrid

/-!
# Local visibility outside the prescribed corner set

A boundary point can be inserted in an auxiliary tetrahedralization.
Thus the visibility theorem for extra vertices applies even when the
given point is absent from the initial mesh.
-/
namespace PolyHex.Prescribed
open Set Cubical

theorem finite_exceptions {K : Set X} {F q : ℕ} (d : Domain K) (Q : Grid K F q) :
    {x ∈ K | ¬ LocalKernel K x}.Finite := by
  refine (finite_range (fun p : Fin F × Fin 4 => (Q.quad p.1).v p.2)).subset ?_
  rintro x ⟨xk,fail⟩
  by_contra miss
  apply fail
  by_cases inside : x ∈ interior K
  · obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp isOpen_interior x inside
    have m := Metric.mem_ball_self (x := x) pos
    have cv := (normSeminorm ℝ X).convex_ball x r
    rw [ball_normSeminorm] at cv
    exact ⟨Metric.ball x r,Metric.ball x r,Metric.isOpen_ball,m,
      Metric.isOpen_ball,subset_closure m,fun y hy z hz =>
        (cv.segment_subset hy.1 hz).trans (sub.trans interior_subset)⟩
  have fr : x ∈ frontier K := ⟨subset_closure xk,inside⟩
  obtain ⟨_,t,_⟩ := initial d Q (fun _ => false)
  obtain ⟨_,s,_,_,_,center,_⟩ := t.insert_at x
  obtain ⟨j,hj⟩ := (s.cover x).mp xk
  exact s.local_kernel d ⟨j,0,center j hj,fr,fun f k e => miss ⟨(f,k),e⟩⟩

#print axioms finite_exceptions
end PolyHex.Prescribed
