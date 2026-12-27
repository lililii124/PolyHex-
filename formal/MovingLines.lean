import HatData

/-!
# Displacements along parallel lines

A displacement of the form x ↦ f(x) D + x is bijective when every
target line has a unique scalar root. For an affine f it suffices
that the directional slope of the resulting map is positive.
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical Filter Topology
noncomputable section

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {t : Compatible Q diag T} {v : X}

def slide (D : X) (f : X → ℝ) (x : X) := f x • D + x

theorem slide_bijective {D : X} {f : X → ℝ}
    (root : ∀ y : X, ∃! a : ℝ, a + f (a • D + y) = 0) :
    Function.Bijective (slide D f) := by
  have undo (x : X) : (-f x) • D + slide D f x = x := by
    simp [slide,neg_smul]
  constructor
  · intro x z h
    have e : -f x = -f z := (root (slide D f z)).unique
      (by rw [← h,undo]; exact neg_add_cancel _)
      (by rw [undo]; exact neg_add_cancel _)
    exact (undo x).symm.trans (by rw [e,h,undo])
  · intro y
    obtain ⟨a,ha,_⟩ := root y
    exact ⟨a • D + y,by
      unfold slide
      rw [← add_assoc,← add_smul,add_comm (f _),ha,zero_smul,zero_add]⟩

theorem slide_affine (D : X) (L : X →ᵃ[ℝ] ℝ) (slope : 0 < 1 + L.linear D) :
    ∃ A : X ≃ᵃ[ℝ] X, ∀ x, A x = slide D L x := by
  have eq (x y : X) : L (x + y) = L.linear x + L y := L.map_vadd y x
  let A : X →ᵃ[ℝ] X := {
    toFun := slide D L
    linear := L.linear.smulRight D + LinearMap.id
    map_vadd' := by
      intro x y
      change slide D L (y + x) = (L.linear y • D + y) + slide D L x
      unfold slide
      rw [eq,add_smul]
      abel }
  have bij : Function.Bijective (slide D L) := by
    apply slide_bijective
    intro y
    have same (a : ℝ) : a + L (a • D + y) = 0 ↔ a = -L y / (1 + L.linear D) := by
      rw [eq,map_smul,smul_eq_mul,eq_div_iff slope.ne']
      constructor <;> intro h <;> linarith
    exact ⟨_,(same _).mpr rfl,fun b h => (same b).mp h⟩
  exact ⟨AffineEquiv.ofBijective (φ := A) bij,fun _ => rfl⟩

theorem increasing_of_right {g : ℝ → ℝ} (cont : Continuous g)
    (right : ∀ a, ∀ᶠ b in 𝓝[>] a, g a < g b) : StrictMono g := by
  intro a b ab
  have later (x : ℝ) (xb : x < b) : ∃ y, x < y ∧ y < b ∧ g x < g y := by
    have gt : ∀ᶠ y in 𝓝[>] x, x < y := self_mem_nhdsWithin
    have lt : ∀ᶠ y in 𝓝[>] x, y < b :=
      (eventually_lt_nhds xb).filter_mono nhdsWithin_le_nhds
    exact (gt.and (lt.and (right x))).exists
  obtain ⟨x,hx,mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ab.le) cont.continuousOn
  have eq : x = b := by
    by_contra h
    obtain ⟨y,xy,yb,lt⟩ := later x (lt_of_le_of_ne hx.2 h)
    exact lt.not_le (mx (show y ∈ Icc a b from ⟨hx.1.trans xy.le,yb.le⟩))
  subst x
  obtain ⟨y,ay,yb,lt⟩ := later a ab
  exact lt.trans_le (mx (show y ∈ Icc a b from ⟨ay.le,yb.le⟩))

#print axioms slide_bijective
#print axioms slide_affine
#print axioms increasing_of_right
end
end PolyHex.Prescribed.Compatible
