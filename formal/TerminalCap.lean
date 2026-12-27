import FacetMultiplicity
import QuadWedge
import Assembly

/-!
# Terminal caps exclude the closed remainder

A full convex piece containing a boundary quadrilateral fills the inward side
near its diagonal crossing. A dilation based at another point of the cap
transports this neighborhood to every point of the relative interior.
-/
namespace PolyHex.Prescribed
open Cubical Set QuadWedge

variable {P H : Set X}

private theorem terminal_cap_side {g : Quad} (cp : Convex ℝ P) (ch : Convex ℝ H)
    (hp : H ⊆ P) (base : g.body ⊆ H) {z : X} (zg : z ∈ g.body)
    (skin : z ∈ frontier P) {L : X →ₗ[ℝ] ℝ} (flat : ∀ y ∈ g.body, L (y-z) = 0)
    (up : Side g z L) (down : Side g z (-L)) {p : X} (ph : p ∈ H)
    (pos : 0 < L (p-z)) {x : X} (hx : x ∈ Assembly.relativeInterior g.body) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ P ⊆ H := by
  obtain ⟨U,o,zu,half⟩ := up ch base ph pos
  have support : ∀ q ∈ P, 0 ≤ L (q-z) := by
    intro q hq
    by_contra! neg
    obtain ⟨W,t,zw,other⟩ := down cp (base.trans hp) hq (neg_pos.mpr neg)
    have sub : U ∩ W ⊆ P := by
      rintro y ⟨yu,yw⟩
      rcases le_total 0 (L (y-z)) with h|h
      · exact hp (half y yu h)
      · exact other y yw (neg_nonneg.mpr h)
    exact skin.2 (interior_maximal sub (o.inter t) ⟨zu,zw⟩)
  have radial := Assembly.relative_radial hx
  rcases radial.extend z zg with rfl|⟨y,hy,a,b,ha,hb,total,eq⟩
  · exact ⟨U,o,zu,fun q hq => half q hq.1 (support q hq.2)⟩
  let f : X → X := fun q => a⁻¹ • (q - b • y)
  have cf : Continuous f := (continuous_id.sub continuous_const).const_smul _
  have fx : f x = z := by
    unfold f
    rw [← eq,add_sub_cancel_right,inv_smul_smul₀ ha.ne']
  refine ⟨f ⁻¹' U,o.preimage cf,show f x ∈ U from fx.symm ▸ zu,?_⟩
  rintro q ⟨qu,qp⟩
  have image : f q - z = a⁻¹ • (q - x) := by
    rw [← fx]
    unfold f
    rw [← smul_sub,sub_sub_sub_cancel_right]
  have nonneg : 0 ≤ L (f q-z) := by
    rw [image,map_smul,smul_eq_mul,← sub_sub_sub_cancel_right q x z,
      map_sub,flat x radial.member,sub_zero]
    exact mul_nonneg (inv_pos.mpr ha).le (support q qp)
  have inside := ch (half (f q) qu nonneg) (base hy) ha.le hb.le total
  unfold f at inside
  rwa [smul_inv_smul₀ ha.ne',sub_add_cancel] at inside

/-- Near each relative interior point of the cap the entire parent lies in H. -/
theorem terminal_cap_near (g : Quad) (cp : Convex ℝ P) (ch : Convex ℝ H)
    (full : (interior H).Nonempty) (hp : H ⊆ P) (base : g.body ⊆ H)
    (skin : g.body ⊆ frontier P) {x : X} (hx : x ∈ Assembly.relativeInterior g.body) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ∩ P ⊆ H := by
  obtain ⟨z,a,b⟩ := g.diagonals
  have zg := g.convex.openSegment_subset (g.corners 0).1 (g.corners 2).1 a
  obtain ⟨L,nz,flat,up,down⟩ := wedge g z a b
  obtain ⟨p,ph,off⟩ := FacetGeometry.off_plane isOpen_interior full nz z
  rcases lt_or_gt_of_ne off with neg|pos
  · have flat' : ∀ y ∈ g.body, (-L) (y-z) = 0 := by
      intro y hy
      rw [LinearMap.neg_apply,flat y hy,neg_zero]
    exact terminal_cap_side cp ch hp base zg (skin zg) flat' down
      (by rw [neg_neg]; exact up) (interior_subset ph) (neg_pos.mpr neg) hx
  · exact terminal_cap_side cp ch hp base zg (skin zg) flat up down
      (interior_subset ph) pos hx

/-- A terminal cap can meet the closed remainder only along its rim. -/
theorem terminal_cap (g : Quad) (cp : Convex ℝ P) (ch : Convex ℝ H)
    (full : (interior H).Nonempty) (hp : H ⊆ P) (base : g.body ⊆ H)
    (skin : g.body ⊆ frontier P) :
    Disjoint (Assembly.relativeInterior g.body) (closure (interior P \ H)) := by
  apply disjoint_left.mpr
  intro x hx hit
  obtain ⟨V,o,xv,sub⟩ := terminal_cap_near g cp ch full hp base skin hx
  obtain ⟨y,yv,yp,yh⟩ := mem_closure_iff.mp hit V o xv
  exact yh (sub ⟨yv,interior_subset yp⟩)

#print axioms terminal_cap_side
#print axioms terminal_cap_near
#print axioms terminal_cap

end PolyHex.Prescribed
