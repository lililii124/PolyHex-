import PanelSystem

/-!
# The four layers and the belt form a family of distinct cells

The contact proof treats closed intersections, including all contacts
between pieces on opposite sides of the mirror.
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed
noncomputable section
abbrev Slot (κ τ : Type) := (Bool × Bool × κ) ⊕ τ

namespace Panels
variable {ι κ τ : Type} {P : Supports ι} (D : Panels P κ τ)

def shape : Slot κ τ → Set Point
  | .inl (m,b,i) => sideLayer P m b (D.patch i)
  | .inr j => beltBody P (D.edgeSet j)

theorem side_ne_belt (m b : Bool) (i j) :
    sideLayer P m b (D.patch i) ≠ beltBody P (D.edgeSet j) := by
  obtain ⟨⟨v,hv,p⟩,⟨w,hw,n⟩⟩ := belt_heights P (D.edge_nonempty j)
  have up := layer_upper P (D.patch_sub i) b
  intro h
  rw [← h] at hv hw
  cases m
  · exact (not_lt_of_ge (up w hw)) n
  · obtain ⟨x,hx,rfl⟩ := (show v ∈ mirror '' layer P b (D.patch i) from hv)
    exact (not_lt_of_ge (neg_nonpos.mpr (up x hx))) p

variable [Fintype ι] [Nonempty ι]

theorem shape_injective : Function.Injective D.shape := by
  rintro (⟨m,b,i⟩|j) (⟨k,d,l⟩|r) h
  · obtain ⟨rfl,rfl,e⟩ := (sideLayer_eq_iff P (D.patch_sub i) (D.patch_sub l)
      (D.patch_nonempty i) (D.patch_nonempty l) m b k d).mp h
    rw [D.patch_injective e]
  · exact (D.side_ne_belt m b i r h).elim
  · exact (D.side_ne_belt k d l j h.symm).elim
  · exact congrArg Sum.inr (D.edge_unique (belt_injective P (D.edge_sub j) (D.edge_sub r) h))

theorem side_belt (m b : Bool) (i j) :
    IsExtreme ℝ (sideLayer P m b (D.patch i))
      (sideLayer P m b (D.patch i) ∩ beltBody P (D.edgeSet j)) := by
  have sg := D.patch_sub i
  have se := D.edge_sub j
  have cv := D.patch_convex i
  have ex := (D.seam i j).1
  cases m <;> cases b
  · exact layerA_belt_extreme P sg se cv ex
  · exact layerB_belt_extreme P D.bounds sg se cv ex
  · exact mirror_layerA_belt_extreme P sg se cv ex
  · exact mirror_layerB_belt_extreme P D.bounds sg se cv ex

theorem belt_side (j) (m b : Bool) (i) :
    IsExtreme ℝ (beltBody P (D.edgeSet j))
      (beltBody P (D.edgeSet j) ∩ sideLayer P m b (D.patch i)) := by
  have sg := D.patch_sub i
  have se := D.edge_sub j
  have cv : Convex ℝ (D.edgeSet j) := convex_segment _ _
  have ex := (D.seam i j).2
  cases m <;> cases b
  · exact belt_layerA_extreme P sg se cv ex
  · exact belt_layerB_extreme P D.bounds sg se cv ex
  · exact belt_mirror_layerA_extreme P sg se cv ex
  · exact belt_mirror_layerB_extreme P D.bounds sg se cv ex

theorem shape_contact (s t : Slot κ τ) :
    IsExtreme ℝ (D.shape s) (D.shape s ∩ D.shape t) := by
  rcases s with ⟨m,b,i⟩|j <;> rcases t with ⟨k,d,l⟩|r
  · exact sideLayer_inter_extreme P (D.patch_sub i) (D.patch_sub l)
      (D.patch_convex i) (D.meet i l) m b k d
  · exact D.side_belt m b i r
  · exact D.belt_side j k d l
  · exact belt_contact P (D.edge_sub j) (D.edge_sub r) (convex_segment _ _) (D.rim_meet j r)

theorem shape_cover (x) : x ∈ solid P ↔ ∃ s, x ∈ D.shape s := by
  have cover := full_coverage P D.bounds D.patch D.edgeSet D.upper_cover D.rim_cover
  dsimp only at cover
  rw [cover,image_union,image_union,image_iUnion,image_iUnion,image_iUnion]
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro (((⟨i,h⟩|⟨i,h⟩)|⟨j,h⟩)|((⟨i,h⟩|⟨i,h⟩)|⟨j,h⟩))
    · exact ⟨.inl (false,false,i),h⟩
    · exact ⟨.inl (false,true,i),h⟩
    · exact ⟨.inr j,Or.inl h⟩
    · exact ⟨.inl (true,false,i),h⟩
    · exact ⟨.inl (true,true,i),h⟩
    · exact ⟨.inr j,Or.inr h⟩
  · rintro ⟨(⟨m,b,i⟩|j),h⟩
    · cases m <;> cases b
      · exact Or.inl (Or.inl (Or.inl ⟨i,h⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨i,h⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨i,h⟩))
      · exact Or.inr (Or.inl (Or.inr ⟨i,h⟩))
    · rcases (show x ∈ sector P (D.edgeSet j) ∪ mirror '' sector P (D.edgeSet j) from h)
        with h|h
      · exact Or.inl (Or.inr ⟨j,h⟩)
      · exact Or.inr (Or.inr ⟨j,h⟩)

#print axioms shape_injective
#print axioms side_ne_belt
#print axioms side_belt
#print axioms belt_side
#print axioms shape_contact
#print axioms shape_cover
end Panels
end
end PolyHex.Reflection
