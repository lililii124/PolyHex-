import MirrorBandWeights
import PanelSeal
import WeightedTransport

/-!
# The 332-cell filling of a band

The same positive weight assignment is used at both ends. Reflection
interchanges all eighty lateral quadrilaterals with their opposite
partners. The two original caps remain whole.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed Reflection
noncomputable section

def topEquiv : Top ≃ Option (Tile × Template) where
  toFun
    | ⟨none,_⟩ => none
    | ⟨some k,j⟩ => some (k,j)
  invFun
    | none => ⟨none,()⟩
    | some (k,j) => ⟨some k,j⟩
  left_inv := by
    rintro ⟨_|k,j⟩
    · change (⟨none,()⟩ : Top) = ⟨none,j⟩
      have e : j = () := @Subsingleton.elim Unit _ _ _
      rw [e]
    · rfl
  right_inv := by rintro (_|⟨k,j⟩) <;> rfl

instance : Finite Top := Finite.of_injective topEquiv topEquiv.injective

theorem top_card : Nat.card Top = 81 := by
  rw [Nat.card_congr topEquiv,Nat.card_eq_fintype_card,Fintype.card_option,
    Fintype.card_prod]
  decide

theorem boundary_card : Nat.card (Bool × Top) = 162 := by
  rw [Nat.card_prod,top_card,Nat.card_eq_fintype_card]
  decide

theorem filling_card : 2 * Nat.card (Bool × Top) + Nat.card Tile = 332 := by
  rw [boundary_card,Nat.card_eq_fintype_card]
  decide

namespace Model
variable (D : Model) {w : Site → ℝ} (hw : ∀ p, 0 < w p)

def endLayer (b : Bool) := if b then D.lo else D.hi
def endBody (b : Bool) := convexHull ℝ (range (D.endLayer b))

def lateral (b : Bool) (k : Tile) : Fin 3 → X :=
  if k.2 then ![D.endLayer b (even k.1),mid (odd k.1),mid (even k.1)]
  else ![D.endLayer b (even k.1),D.endLayer b (odd k.1),mid (odd k.1)]

theorem lateral_top (k) : D.lateral false k = D.triple k := rfl

theorem lateral_bottom (k) : D.lateral true k = flatFlip ∘ D.triple k := by
  funext j
  obtain ⟨i,b⟩ := k
  cases b <;> fin_cases j <;>
    simp [lateral,triple,endLayer,D.flip_hi,flip_mid]

theorem lateral_independent (b k) : AffineIndependent ℝ (D.lateral b k) := by
  cases b
  · exact D.triple_independent k
  · rw [D.lateral_bottom]
    exact (D.triple_independent k).map' flatFlip.toLinearMap.toAffineMap flatFlip.injective

def bothNets (b k) : QuadNet (Tri (D.lateral b k)) Template :=
  WeightedTriangle.net (D.lateral_independent b k) (weights_pos hw k)

theorem cap_body_eq (b : Bool) : (D.panels hw).panel b ⟨none,()⟩ = D.endBody b := by
  rw [Panels.panel,D.cap_panel,D.cap_body]
  cases b
  · rfl
  · change flatFlip.toLinearMap '' convexHull ℝ (range D.hi) = convexHull ℝ (range D.lo)
    rw [LinearMap.image_convexHull,← range_comp]
    exact congrArg (fun f => convexHull ℝ (range f)) (funext D.flip_hi)

theorem side_body_eq (b : Bool) (k : Tile) (j : Template) :
    (D.panels hw).panel b ⟨some k,j⟩ = ((D.bothNets hw b k).g j).body := by
  rw [Panels.panel,D.side_panel]
  cases b
  · rfl
  · let M := (Projection.linearLift flatFlip).toLinearMap
    have one (x : X) : Projection.D M x = 1 := by
      change Projection.D (Projection.block flatFlip.toLinearMap 0 0 1) _ = _
      simp [Projection.denominator_block]
    have sends (i) : Projection.F M (D.triple k i) = D.lateral true k i := by
      rw [D.lateral_bottom]
      exact congrFun (Projection.linear_image flatFlip) _
    have image := WeightedTriangle.net_map (D.triple_independent k) (weights_pos hw k)
      (D.lateral_independent true k) (weights_pos hw k) (M := M)
      (fun i => (one _).symm ▸ one_pos) sends (one_pos : (0:ℝ) < 1)
      (fun i => by rw [one,mul_one,one_mul]) j
    rw [show Projection.F M = flatFlip from Projection.linear_image flatFlip] at image
    exact image

def Skin (S : Set X) : Prop :=
  (∃ b, S = D.endBody b) ∨ ∃ b k j, S = ((D.bothNets hw b k).g j).body

theorem skin_iff (S : Set X) : (∃ t : Bool × Top, S = (D.panels hw).panel t.1 t.2) ↔
    D.Skin hw S := by
  constructor
  · rintro ⟨⟨b,⟨_|k,j⟩⟩,eq⟩
    · have h : j = () := @Subsingleton.elim Unit _ _ _
      subst j
      exact Or.inl ⟨b,eq.trans (D.cap_body_eq hw b)⟩
    · exact Or.inr ⟨b,k,j,eq.trans (D.side_body_eq hw b k j)⟩
  · rintro (⟨b,rfl⟩|⟨b,k,j,rfl⟩)
    · exact ⟨(b,⟨none,()⟩),(D.cap_body_eq hw b).symm⟩
    · exact ⟨(b,⟨some k,j⟩),(D.side_body_eq hw b k j).symm⟩

theorem filling :
    ∃ L : HexFilling (flat '' solid D.supports) (Fin 332),
      (∀ S, (L.HasFacet S ∧ S ⊆ frontier (flat '' solid D.supports)) ↔ D.Skin hw S) ∧
      (∀ b, L.HasFacet (D.endBody b)) ∧
      (∀ b k, WeightedTriangle.Carried L (D.lateral b k) (weights w k)) ∧
      (D.Rational → (∀ p, PolyHex.Rational.Scalar (w p)) → L.Rational) := by
  have h := (D.panels hw).reflection_filling
  dsimp only at h
  rw [filling_card] at h
  obtain ⟨L,bd,rat⟩ := h
  have skin := fun S => (bd S).trans (D.skin_iff hw S)
  refine ⟨L,skin,fun b => ((skin _).mpr (Or.inl ⟨b,rfl⟩)).1,?_,
    fun hr rw => rat (hr.panels hw rw)⟩
  intro b k
  exact ⟨D.lateral_independent b k,weights_pos hw k,
    fun j => ((skin _).mpr (Or.inr ⟨b,k,j,rfl⟩)).1⟩

#print axioms lateral_top
#print axioms lateral_bottom
#print axioms lateral_independent
#print axioms bothNets
#print axioms cap_body_eq
#print axioms side_body_eq
#print axioms skin_iff
#print axioms filling
end Model
#print axioms topEquiv
#print axioms top_card
#print axioms boundary_card
#print axioms filling_card
end
end PolyHex.MirrorBand
