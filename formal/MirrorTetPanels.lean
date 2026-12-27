import MirrorTetCuts
import PanelSeal

/-!
# Installing a symmetric boundary on the reflection tetrahedron

The upper triangle and the two half triangles share unsplit edges
through the upper vertex. Each of the three rim edges has one interior
cut. This supplies all incidence data required by the reflection filling.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

variable {J : Fin 3 → Type} (D : ∀ k, QuadNet (Tri (face k)) (J k))
  (cut : Fin 3 → X)
  (inside : ∀ k, cut k ∈ openSegment ℝ (tip k false) (tip k true))
  (side : ∀ k b, (D k).Edge u (tip k b))
  (trace : ∀ k b, (D k).Edge (tip k b) (cut k))

include inside trace in
theorem along (s : Fin 3 × Bool) :
    (net D side).Edge (flat ((part cut s).1,0)) (flat ((part cut s).2,0)) := by
  change (net D side).Edge (flat (foot (tip s.1 s.2),0)) (flat (foot (cut s.1),0))
  rw [tip_ground,cut_ground cut inside,net_edge]
  exact ⟨s.1,trace s.1 s.2⟩

def panels : Panels P (Σ k, J k) (Fin 3 × Bool) :=
  (net D side).panels (part cut) height (part_cover cut inside) (part_unique cut inside)
    (part_ne cut inside) (along D cut inside side trace)

theorem panels_g (s : Σ k, J k) :
    (panels D cut inside side trace).g s = (D s.1).g s.2 := rfl

def display (b : Bool) (k : Fin 3) (a : J k) : Set X :=
  if b then flatFlip '' ((D k).g a).body else ((D k).g a).body

theorem panels_eq (b : Bool) (k : Fin 3) (a : J k) :
    (panels D cut inside side trace).panel b ⟨k,a⟩ = display D b k a := rfl

theorem panels_rational :
    (∀ s x, RationalPoint (((panels D cut inside side trace).g s).v x)) ↔
      ∀ k, (D k).Rational := net_rational D side

include cut inside side trace in
theorem display_skin (x : X) :
    x ∈ frontier (flat '' solid P) ↔ ∃ b k a, x ∈ display D b k a := by
  rw [(panels D cut inside side trace).skin]
  exact ⟨fun ⟨⟨b,k,a⟩,h⟩ => ⟨b,k,a,h⟩,fun ⟨b,k,a,h⟩ => ⟨⟨b,k,a⟩,h⟩⟩

include cut inside side trace in
theorem display_distinct {b c : Bool} {k l : Fin 3} {a : J k} {d : J l}
    (eq : display D b k a = display D c l d) :
    (b, (⟨k,a⟩ : Σ k, J k)) = (c, ⟨l,d⟩) :=
  (panels D cut inside side trace).panel_injective eq

theorem display_count (total : Nat.card (Σ k, J k) = 20) :
    Nat.card (Bool × (Σ k, J k)) = 40 := by
  letI := Nat.finite_of_card_ne_zero (show Nat.card (Σ k, J k) ≠ 0 by omega)
  rw [Nat.card_prod,total]
  norm_num

theorem cell_count (total : Nat.card (Σ k, J k) = 20) :
    Nat.card (Slot (Σ k, J k) (Fin 3 × Bool)) = 86 := by
  letI := Nat.finite_of_card_ne_zero (show Nat.card (Σ k, J k) ≠ 0 by omega)
  rw [slot_card,display_count total,Nat.card_prod]
  norm_num

#print axioms along
#print axioms panels
#print axioms panels_g
#print axioms panels_eq
#print axioms panels_rational
#print axioms display_skin
#print axioms display_distinct
#print axioms display_count
#print axioms cell_count
end
end PolyHex.MirrorTet
