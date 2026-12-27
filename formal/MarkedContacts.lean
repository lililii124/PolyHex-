import FaceTraces

/-!
# Common triangles, common edges and single-vertex contacts

The color of the third vertex may differ on the two sides of an edge.
The trace on the edge nevertheless depends only on the two endpoints.
-/
namespace PolyHex.TileRule
open Set Cubical Prescribed
open LocalSplit (Common)
noncomputable section
variable {K B : Set X} {I J : Type} {L : HexFilling K I} {N : HexFilling B J}
  {v u : LocalSplit.Tet} {Z : Relation} {w : Weight} {s x y : X}

theorem third (hv : AffineIndependent ℝ v) (hx : x ∈ range v) (hy : y ∈ range v) :
    ∃ s ∈ range v, s ≠ x ∧ s ≠ y := by
  obtain ⟨i,rfl⟩ := hx
  obtain ⟨j,rfl⟩ := hy
  obtain ⟨k,ki,kj⟩ := (by decide : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j) i j
  exact ⟨v k,mem_range_self k,fun e => ki (hv.injective e),fun e => kj (hv.injective e)⟩

namespace Ready
variable (h : Ready w Z L v) (g : Ready w Z N u)

include h in
theorem split (hv : AffineIndependent ℝ v) (hx : x ∈ range v) (hy : y ∈ range v)
    (ne : x ≠ y) (e : Z x y) :
    L.HasFace (segment ℝ x (splitPoint w x y)) ∧ L.HasFace (segment ℝ (splitPoint w x y) y) := by
  obtain ⟨s,hs,sx,sy⟩ := third hv hx hy
  have t := h.traces hs hx hy sx sy ne e
  by_cases b : Z s x
  · exact ⟨(t.2 b).left,(t.2 b).right⟩
  · exact ⟨(t.1 b).left,(t.1 b).right⟩

include h in
theorem whole (hv : AffineIndependent ℝ v) (hx : x ∈ range v) (hy : y ∈ range v)
    (ne : x ≠ y) (e : ¬ Z x y) : L.HasFace (segment ℝ x y) := by
  obtain ⟨s,hs,sx,sy⟩ := third hv hx hy
  by_cases b : Z x s
  · rw [segment_symm]
    exact ((h.traces hy hx hs ne.symm sy.symm sx.symm b).1 (mt (h.symm hy hx).mp e)).whole
  · exact ((h.traces hx hy hs ne sx.symm sy.symm (h.two hx hy hs e b)).1 e).whole

include h in
theorem vertex (hv : AffineIndependent ℝ v) (hx : x ∈ range v) : L.HasFace {x} := by
  obtain ⟨y,hy,ne,_⟩ := third hv hx hx
  have a : ∃ z, L.HasFace (segment ℝ x z) := by
    by_cases e : Z x y
    · exact ⟨_,(h.split hv hx hy ne.symm e).1⟩
    · exact ⟨_,h.whole hv hx hy ne.symm e⟩
  obtain ⟨z,hz⟩ := a
  exact L.face_of_face hz ⟨isClosed_singleton,convex_singleton _,
    isExtreme_singleton.mpr (segment_endpoint x z)⟩

include h g in
theorem common_edge (hv : AffineIndependent ℝ v) (hu : AffineIndependent ℝ u)
    (hx : x ∈ range v ∩ range u) (hy : y ∈ range v ∩ range u) (ne : x ≠ y)
    {p : X} (hp : p ∈ segment ℝ x y) : ∃ S, p ∈ S ∧ L.HasFace S ∧ N.HasFace S := by
  by_cases e : Z x y
  · have a := h.split hv hx.1 hy.1 ne e
    have b := g.split hu hx.2 hy.2 ne e
    rw [QuadNet.Edge.split (openSegment_subset_segment ℝ _ _ (split_between w x y))] at hp
    rcases hp with left|right
    · exact ⟨_,left,a.1,b.1⟩
    · exact ⟨_,right,a.2,b.2⟩
  · exact ⟨_,hp,h.whole hv hx.1 hy.1 ne e,g.whole hu hx.2 hy.2 ne e⟩

include h g in
theorem common_triangle (hs : s ∈ range v ∩ range u) (hx : x ∈ range v ∩ range u)
    (hy : y ∈ range v ∩ range u) (sx : s ≠ x) (sy : s ≠ y) (xy : x ≠ y) :
    Common L N (Tri ![s,x,y]) := by
  have r (a b d : X) (ha : a ∈ range v ∩ range u) (hb : b ∈ range v ∩ range u)
      (hd : d ∈ range v ∩ range u) (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d) (z : Z b d) :
      (¬ Z a b → Common L N (Tri ![a,b,d])) ∧
      (Z a b → Common L N (Tri ![center a b d,b,d])) := by
    have l := h.traces ha.1 hb.1 hd.1 ab ad bd z
    have t := g.traces ha.2 hb.2 hd.2 ab ad bd z
    exact ⟨fun e => (l.1 e).common (t.1 e),fun e => (l.2 e).common (t.2 e)⟩
  by_cases a : Z s x
  · by_cases b : Z x y
    · have c := (h.symm hs.1 hy.1).mp (h.trans hs.1 hx.1 hy.1 a b)
      intro p hp
      rcases fan_cover s x y hp with f|f|f
      · exact (r s x y hs hx hy sx sy xy b).2 a p f
      · exact (r x y s hx hy hs xy sx.symm sy.symm c).2 b p f
      · exact (r y s x hy hs hx sy.symm xy.symm sx a).2 c p f
    · rw [tri_cycle,tri_cycle]
      exact (r y s x hy hs hx sy.symm xy.symm sx a).1
        (fun c => b (h.trans hx.1 hs.1 hy.1 ((h.symm hs.1 hx.1).mp a) ((h.symm hy.1 hs.1).mp c)))
  · by_cases b : Z s y
    · rw [tri_cycle,tri_swap]
      exact (r x s y hx hs hy sx.symm xy sy b).1 (mt (h.symm hx.1 hs.1).mp a)
    · exact (r s x y hs hx hy sx sy xy (h.two hs.1 hx.1 hy.1 a b)).1 a

#print axioms split
#print axioms whole
#print axioms vertex
#print axioms common_edge
#print axioms common_triangle
end Ready
#print axioms third
end
end PolyHex.TileRule
