import QuadNet
import PanelSystem
import RadialCaps

/-!
# Assembling a subdivided surface and installing it on a reflection solid

Cross-patch contacts are certified by the closed edges of both meshes
through each point. The segments used to exclude duplicate panels
need not themselves be unsplit mesh edges.
-/
namespace PolyHex.Prescribed.QuadNet
open Set Cubical Reflection
noncomputable section
variable {I : Type} {J : I → Type} {S : I → Set X} {U : Set X}
  (D : ∀ i, QuadNet (S i) (J i))

def Agree : Prop :=
  ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∈ S j →
    ∃ a b, x ∈ segment ℝ a b ∧ (D i).Edge a b ∧ (D j).Edge a b

theorem layout : Assembly.Layout S (fun i j => ((D i).g j).body) where
  closed _ _ := (finite_range _).isCompact_convexHull.isClosed
  convex i j := ((D i).g j).convex
  cover i := (D i).covers
  meet i := (D i).meet

theorem interfaces (agree : Agree D) :
    Assembly.Interfaces S (fun i j => ((D i).g j).body) := by
  intro i j ne x hi hj
  obtain ⟨a,b,hx,l,r⟩ := agree i j ne x hi hj
  exact ⟨_,hx,l.witness,r.witness⟩

variable (cover : (⋃ i, S i) = U) (agree : Agree D)
  (sep : ∀ i j, i ≠ j → ∃ a b, S i ∩ S j ⊆ segment ℝ a b)

def join : QuadNet U (Σ i, J i) where
  g s := (D s.1).g s.2
  cover := by
    ext x
    rw [← cover,mem_iUnion,mem_iUnion]
    constructor
    · rintro ⟨⟨i,k⟩,h⟩
      exact ⟨i,(D i).subset k h⟩
    · rintro ⟨i,h⟩
      obtain ⟨k,hk⟩ := ((D i).covers x).mp h
      exact ⟨⟨i,k⟩,hk⟩
  distinct := by
    rintro ⟨i,u⟩ ⟨j,v⟩ h
    change ((D i).g u).body = ((D j).g v).body at h
    by_cases e : i = j
    · subst j
      have eq := (D i).distinct h
      subst v
      rfl
    obtain ⟨a,b,t⟩ := sep i j e
    exact (((D i).g u).not_in_segment a b
      ((subset_inter ((D i).subset u) (h.subset.trans ((D j).subset v))).trans t)).elim
  meet s t := ((layout D).contact (interfaces D agree) s.1 t.1
    ((layout D).mem_faces _ s.2) ((layout D).mem_faces _ t.2)).extreme

theorem join_edge {a b} : (join D cover agree sep).Edge a b ↔ ∃ i, (D i).Edge a b := by
  constructor
  · rintro ⟨⟨i,k⟩,h⟩
    exact ⟨i,k,h⟩
  · rintro ⟨i,k,h⟩
    exact ⟨⟨i,k⟩,h⟩

theorem join_rat : (join D cover agree sep).Rational ↔ ∀ i, (D i).Rational :=
  ⟨fun h i k => h ⟨i,k⟩, fun h s => h s.1 s.2⟩

variable {ι κ τ : Type} {P : Supports ι}

def panels (A : QuadNet (flat '' surface P) κ) (edge : τ → Plane × Plane)
    (hb : HeightBound P) (hc : (⋃ j, strand (edge j)) = rim P)
    (he : Function.Injective (fun j => strand (edge j))) (hne : ∀ j, (edge j).1 ≠ (edge j).2)
    (along : ∀ j, A.Edge (flat ((edge j).1,0)) (flat ((edge j).2,0))) : Panels P κ τ where
  g := A.g
  edge := edge
  bounds := hb
  upper_cover := by
    unfold sheet
    rw [← image_iUnion,A.cover]
    simp [image_image]
  rim_cover := hc
  unique := A.distinct
  edge_unique := he
  ne := hne
  meet := by
    intro i j
    apply radial_flat_extreme_iff.mp
    unfold sheet
    rw [image_inter flat.injective,flat_radial_patch,flat_radial_patch]
    exact A.meet i j
  along := by
    intro j
    obtain ⟨i,h⟩ := along j
    refine ⟨i,radial_flat_extreme_iff.mp ?_⟩
    unfold sheet strand
    rw [flat_radial_patch,flat_liftRim_segment]
    exact h

#print axioms layout
#print axioms interfaces
#print axioms join
#print axioms join_edge
#print axioms join_rat
#print axioms panels
end
end PolyHex.Prescribed.QuadNet
