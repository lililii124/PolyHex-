import QuadWedge
import FacetMultiplicity

/-!
# Support planes at a shared side

The two oriented half-planes can agree on a flat seam. The side of the
solid is deliberately left unspecified, so a reflex edge is allowed.
-/
namespace PolyHex.Prescribed
open Cubical Set

def OnFold (A : Set X) (v : X) (L M : X →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ A, (L x = L v ∧ M v ≤ M x) ∨ (M x = M v ∧ L v ≤ L x)

namespace Quad

theorem plane (g : Quad) {v : X} (h : v ∈ g.body) :
    ∃ L : X →ₗ[ℝ] ℝ, L ≠ 0 ∧ ∀ x ∈ g.body, L x = L v := by
  obtain ⟨z,a,b⟩ := g.diagonals
  obtain ⟨L,n,zero,_⟩ := QuadWedge.wedge g z a b
  have eq (x) (hx : x ∈ g.body) : L x = L z := sub_eq_zero.mp ((map_sub L x z).symm.trans (zero x hx))
  exact ⟨L,n,fun x hx => (eq x hx).trans (eq v h).symm⟩

theorem flat_fold {A : Set X} {v : X} {L : X →ₗ[ℝ] ℝ}
    (nz : L ≠ 0) (flat : ∀ x ∈ A, L x = L v) :
    ∃ L M : X →ₗ[ℝ] ℝ, (∃ w, L w < 0 ∧ M w < 0) ∧ OnFold A v L M := by
  obtain ⟨x,_,ne⟩ := FacetGeometry.off_plane isOpen_univ univ_nonempty nz v
  refine ⟨L,L,?_,fun y hy => Or.inl ⟨flat y hy,(flat y hy).symm.le⟩⟩
  rcases lt_or_gt_of_ne ne with a|a
  · exact ⟨_,a,a⟩
  · exact ⟨-(x-v),by rw [map_neg]; exact neg_neg_of_pos a,
      by rw [map_neg]; exact neg_neg_of_pos a⟩

private theorem across (g : Quad) (i : Fin 4) {z : X}
    (a : z ∈ openSegment ℝ (g.v 0) (g.v 2))
    (b : z ∈ openSegment ℝ (g.v 1) (g.v 3)) :
    z ∈ openSegment ℝ (g.v i) (g.v (i+2)) := by
  fin_cases i
  · exact a
  · exact b
  · rw [openSegment_symm]; exact a
  · rw [openSegment_symm]; exact b

private theorem lift_side {x y z v : X} {L : X →ₗ[ℝ] ℝ}
    (e : L x = L v) (h : z ∈ openSegment ℝ x y) (p : L v ≤ L z) : L v ≤ L y := by
  obtain ⟨a,b,_,hb,h,rfl⟩ := h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,e] at p
  apply le_of_mul_le_mul_left _ hb
  linarith only [p, congrArg (fun t : ℝ => t * L v) h]

private theorem higher (g : Quad) (i : Fin 4) {z v : X} {L : X →ₗ[ℝ] ℝ}
    (a : z ∈ openSegment ℝ (g.v 0) (g.v 2))
    (b : z ∈ openSegment ℝ (g.v 1) (g.v 3))
    (e : L (g.v i) = L v) (r : L (g.v (i+1)) = L v) (hz : L v ≤ L z) :
    ∀ x ∈ g.body, L v ≤ L x := by
  have hs : range g.v ⊆ {x | L v ≤ L x} := by
    rintro _ ⟨j,rfl⟩
    rcases (by decide : ∀ i j : Fin 4, j=i ∨ j=i+1 ∨ j=i+2 ∨ j=i+1+2) i j with h|h|h|h <;> subst j
    · exact e.ge
    · exact r.ge
    · exact lift_side e (g.across i a b) hz
    · exact lift_side r (g.across (i+1) a b) hz
  exact fun _ hx => convexHull_min hs (convex_halfSpace_ge L.isLinear _) hx

private theorem turn (g h : Quad) (i : Fin 4) {v : X} {L : X →ₗ[ℝ] ℝ}
    (flat : ∀ x ∈ h.body, L x = L v)
    (away : ∃ x ∈ g.body, L x ≠ L v)
    (p : g.v i ∈ h.body) (q : g.v (i+1) ∈ h.body) :
    ∃ N : X →ₗ[ℝ] ℝ, (∀ x ∈ h.body, N x = N v) ∧
      (∀ x ∈ g.body, N v ≤ N x) ∧ ∃ x ∈ g.body, N v < N x := by
  obtain ⟨z,a,b⟩ := g.diagonals
  obtain ⟨x,hx,ne⟩ := away
  rcases le_total (L v) (L z) with e|e
  · have pos := g.higher i a b (flat _ p) (flat _ q) e
    exact ⟨L,flat,pos,x,hx,lt_of_le_of_ne (pos x hx) ne.symm⟩
  · have neg (y) (hy : y ∈ h.body) : (-L) y = (-L) v := congrArg Neg.neg (flat y hy)
    have pos := g.higher i a b (neg _ p) (neg _ q) (neg_le_neg e)
    have ne' : (-L) v ≠ (-L) x := fun he => ne (neg_injective he.symm)
    exact ⟨-L,neg,pos,x,hx,lt_of_le_of_ne (pos x hx) ne'⟩

theorem folded (g h : Quad) {v : X} (vg : v ∈ g.body) (vh : v ∈ h.body)
    (i j : Fin 4) (pg : g.v i ∈ h.body) (qg : g.v (i+1) ∈ h.body)
    (ph : h.v j ∈ g.body) (qh : h.v (j+1) ∈ g.body) :
    ∃ L M : X →ₗ[ℝ] ℝ, (∃ w, L w < 0 ∧ M w < 0) ∧ OnFold (g.body ∪ h.body) v L M := by
  obtain ⟨L,nL,a⟩ := g.plane vg
  obtain ⟨M,nM,b⟩ := h.plane vh
  by_cases left : ∀ x ∈ h.body, L x = L v
  · exact flat_fold nL (fun x hx => hx.elim (a x) (left x))
  by_cases right : ∀ x ∈ g.body, M x = M v
  · exact flat_fold nM (fun x hx => hx.elim (right x) (b x))
  push_neg at left right
  obtain ⟨P,p,sp,x,hx,px⟩ := h.turn g j a left ph qh
  obtain ⟨N,r,sr,y,hy,ry⟩ := g.turn h i b right pg qg
  refine ⟨P,N,⟨(v-x)+(v-y),?_,?_⟩,?_⟩
  · rw [map_add,map_sub,map_sub,p _ hy,sub_self,add_zero]
    exact sub_neg.mpr px
  · rw [map_add,map_sub,map_sub,r _ hx,sub_self,zero_add]
    exact sub_neg.mpr ry
  · rintro u (hu|hu)
    · exact Or.inl ⟨p _ hu,sr _ hu⟩
    · exact Or.inr ⟨r _ hu,sp _ hu⟩

#print axioms plane
#print axioms flat_fold
#print axioms folded

end Quad
end PolyHex.Prescribed
