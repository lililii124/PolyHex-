import PeakFaces
import PeakCount
import BoundaryApex

/-!
# No third tetrahedron meets the open base diagonal

At the crossing of the diagonals a neighborhood on the apex side of
the base plane belongs to the pyramid. The opposite open half-ball is
connected and misses the frontier, so it must be entirely outside.
-/
namespace PolyHex.Prescribed.Peaks
open Cubical Set
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X}

def Free (_p : Peaks r univ z) (i : Fin U) : Prop :=
  ∀ j : Fin F × Bool, Tet (r.vertices i) ≠ peak (z j.1) (Q.triangle diag j)

private theorem avoid_half {V : Set X} {c : X} (cl : IsClosed K)
    (bd : c ∈ frontier K) (o : IsOpen V) (m : c ∈ V)
    (L : X →ₗ[ℝ] ℝ) (up : ∀ x ∈ V, L c ≤ L x → x ∈ K)
    (plane : ∀ x ∈ V ∩ frontier K, L x = L c) :
    ∃ W : Set X, IsOpen W ∧ c ∈ W ∧ ∀ x ∈ W ∩ K, L c ≤ L x := by
  obtain ⟨d,pos,sub⟩ := Metric.isOpen_iff.mp o c m
  let B := Metric.ball c d
  have bc : c ∈ B := Metric.mem_ball_self pos
  let N := B ∩ {x | L x < L c}
  have cb : Convex ℝ B := by
    have h := (normSeminorm ℝ X).convex_ball c d
    rw [ball_normSeminorm] at h
    exact h
  have pc : IsPreconnected N := (cb.inter
    (convex_halfSpace_lt L.isLinear _)).isPreconnected
  have inside : N ∩ K ⊆ interior K := by
    rintro x ⟨⟨hx,neg⟩,hk⟩
    by_contra no
    exact (ne_of_lt neg) (plane x ⟨sub hx,subset_closure hk,no⟩)
  have cover : N ⊆ interior K ∪ Kᶜ := by
    intro x hx
    by_cases hk : x ∈ K
    · exact Or.inl (inside ⟨hx,hk⟩)
    · exact Or.inr hk
  refine ⟨B,Metric.isOpen_ball,bc,?_⟩
  rintro x ⟨hx,hk⟩
  by_contra! lt
  have hit : (N ∩ interior K).Nonempty := ⟨x,⟨hx,lt⟩,inside ⟨⟨hx,lt⟩,hk⟩⟩
  have low := IsPreconnected.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
    (disjoint_left.mpr (fun _ hi ho => ho (interior_subset hi))) cover hit pc
  have all : B ⊆ K := by
    intro y hy
    rcases le_or_gt (L c) (L y) with h|h
    · exact up y (sub hy) h
    · exact interior_subset (low ⟨hy,h⟩)
  exact bd.2 (interior_maximal all Metric.isOpen_ball bc)

variable (p : Peaks r univ z)

include p in
theorem near_crossing (f : Fin F) {c : X}
    (a : c ∈ openSegment ℝ ((Q.quad f).v 0) ((Q.quad f).v 2))
    (b : c ∈ openSegment ℝ ((Q.quad f).v 1) ((Q.quad f).v 3)) :
    ∃ W : Set X, IsOpen W ∧ c ∈ W ∧ W ∩ K ⊆ peak (z f) (Q.quad f).body := by
  have m := (Q.quad f).convex.openSegment_subset ((Q.quad f).corners _).1
    ((Q.quad f).corners _).1 a
  have bd := (Q.skin c).mpr ⟨f,m⟩
  obtain ⟨L,d,pos,flat⟩ := (Q.quad f).peak_height (p.full (mem_univ f))
  have zero (i) : L ((Q.quad f).v i-c) = 0 := by
    rw [map_sub,flat _ ((Q.quad f).corners i).1,flat _ m,sub_self]
  have side := QuadWedge.side_of_normal (Q.quad f) c a b (zero 0) (zero 1)
  have above : 0 < L (z f-c) := by rw [map_sub,flat _ m]; exact sub_pos.mpr pos
  have apex : z f ∈ peak (z f) (Q.quad f).body := subset_convexHull ℝ _ (mem_insert _ _)
  obtain ⟨V,ov,vc,half⟩ := side (convex_convexHull ℝ _) (peak_base _ _) apex above
  obtain ⟨W,ow,wc,touch⟩ := Q.quads_near c
  have high : ∀ x ∈ W ∩ V, L c ≤ L x → x ∈ K := by
    intro x hx hxL
    apply p.subset (mem_univ f)
    exact half x hx.2 (by rw [map_sub]; exact sub_nonneg.mpr hxL)
  have plane : ∀ x ∈ (W ∩ V) ∩ frontier K, L x = L c := by
    rintro x ⟨⟨xw,_⟩,fr⟩
    obtain ⟨g,cg,xg⟩ := touch x ⟨xw,fr⟩
    have sub := (Q.quad f).center_forces (Q.meet f g)
      ((Q.quad f).convex.inter (Q.quad g).convex) ⟨m,cg⟩ a b
    have sub' : (Q.quad f).body ⊆ (Q.quad g).body := sub.trans inter_subset_right
    have ex := Q.meet g f
    rw [inter_eq_self_of_subset_right sub'] at ex
    exact (flat _ ((Quad.rigid ex).symm.subset xg)).trans (flat _ m).symm
  obtain ⟨D,op,dc,above'⟩ :=
    avoid_half r.toRefined.closed bd (ow.inter ov) ⟨wc,vc⟩ L high plane
  refine ⟨D ∩ V,op.inter ov,⟨dc,vc⟩,?_⟩
  rintro x ⟨⟨xd,xv⟩,xk⟩
  exact half x xv (by rw [map_sub]; exact sub_nonneg.mpr (above' x ⟨xd,xk⟩))

theorem no_diag (f : Fin F) (i : Fin U) (h : p.Free i) :
    Q.diagPoint diag f ∉ Tet (r.vertices i) := by
  intro hit
  obtain ⟨c,a,b⟩ := (Q.quad f).diagonals
  obtain ⟨W,o,wc,incl⟩ := p.near_crossing f a b
  have ci : c ∈ Tet (r.vertices i) := by
    apply r.diagonal_subset f i hit
    cases diag f
    · exact openSegment_subset_segment ℝ _ _ a
    · exact openSegment_subset_segment ℝ _ _ b
  have full : (interior (Tet (r.vertices i))).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr
      ((r.independent i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by rw [Module.finrank_pi,Fintype.card_fin,Fintype.card_fin]))
  obtain ⟨y,hy⟩ := full
  obtain ⟨x,hx,line⟩ := FacetGeometry.near_point o wc y
  have xi : x ∈ interior (Tet (r.vertices i)) :=
    (convex_convexHull ℝ _).openSegment_self_interior_subset_interior ci hy line
  have tx := interior_subset xi
  obtain ⟨k,hk⟩ := (peak_quad Q diag f (z f) x).mp
    (incl ⟨hx,(r.cover x).mpr ⟨i,tx⟩⟩)
  obtain ⟨j,ej⟩ := p.base f (mem_univ f) k
  have jx := ej.symm.subset hk
  have left := FacetGeometry.extreme_interior (r.contact i j) xi ⟨tx,jx⟩
  have sub : Tet (r.vertices i) ⊆ Tet (r.vertices j) := left.symm.subset.trans inter_subset_right
  have right := FacetGeometry.extreme_interior (r.contact j i) (interior_mono sub xi) ⟨jx,tx⟩
  exact h (f,k) (left.symm.trans ((inter_comm _ _).trans (right.trans ej)))

#print axioms Free
#print axioms near_crossing
#print axioms no_diag

end PolyHex.Prescribed.Peaks
