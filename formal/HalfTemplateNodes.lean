import HalfTemplate

/-!
# The eight geometric vertices of the half triangle

The incidence table records the outer circuit in positions 0 to 3 and
the inner circuit in positions 4 to 7.
-/

namespace PolyHex.HalfTemplate
open Cubical Set Prescribed
noncomputable section

def abscissa : Fin 8 → ℕ := ![0,10,0,0,2,6,2,1]
def ordinate : Fin 8 → ℕ := ![0,0,10,5,2,2,6,4]

def node (r : Fin 8) := embed ((abscissa r : ℝ), (ordinate r : ℝ))

def layout : Fin 5 → Fin 4 → Fin 8 :=
  ![![4,5,6,7], ![0,1,5,4], ![1,2,6,5], ![2,3,7,6], ![3,0,4,7]]

theorem node_injective : Function.Injective node := by
  intro a b h
  have e := embed_injective h
  have u : abscissa a = abscissa b := Nat.cast_injective (R := ℝ) (congrArg Prod.fst e)
  have v : ordinate a = ordinate b := Nat.cast_injective (R := ℝ) (congrArg Prod.snd e)
  exact (by decide : ∀ a b, abscissa a = abscissa b → ordinate a = ordinate b → a = b) a b u v

theorem corner (k : Fin 5) (j : Fin 4) : (quad k).v j = node (layout k j) := by
  rw [quad_v]
  unfold node
  apply congrArg embed
  fin_cases k <;> fin_cases j <;>
    norm_num [layout, vertex, tile, Template.quad, abscissa, ordinate]
  all_goals first | exact ⟨rfl, rfl⟩ | exact ⟨(Nat.cast_one (R := ℝ)).symm, rfl⟩

theorem node_outer : node 0 = s ∧ node 1 = i ∧ node 2 = m ∧ node 3 = d := by
  norm_num [node, abscissa, ordinate, s, i, m, d]

theorem node_rational (r : Fin 8) : RationalPoint (node r) := by
  intro j
  fin_cases j
  · exact ⟨abscissa r, Rat.cast_natCast _⟩
  · exact ⟨ordinate r, Rat.cast_natCast _⟩
  · exact ⟨0, Rat.cast_zero⟩

theorem rational (k : Fin 5) (j : Fin 4) : RationalPoint ((quad k).v j) := by
  rw [corner]
  exact node_rational _

def vertices : Set X := ⋃ k, range (quad k).v

theorem vertices_eq : vertices = range node := by
  ext x
  rw [vertices, mem_iUnion]
  constructor
  · rintro ⟨k, j, rfl⟩
    exact ⟨layout k j, (corner k j).symm⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨k, j, eq⟩ := (by decide : ∀ r, ∃ k j, layout k j = r) r
    exact ⟨k, j, (corner k j).trans (congrArg node eq)⟩

theorem vertices_card : Nat.card vertices = 8 := by
  rw [vertices_eq, Nat.card_congr (Equiv.ofInjective node node_injective).symm]
  simp

theorem ordered : s 1 < d 1 ∧ d 1 < m 1 := by
  change (0:ℝ) < 5 ∧ (5:ℝ) < 10
  norm_num

theorem bisection : (1/2:ℝ) • s + (1/2:ℝ) • m = d := by
  funext j
  fin_cases j <;> norm_num [s, m, d, embed]

theorem between : d ∈ openSegment ℝ s m :=
  ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, bisection⟩

theorem node_si (r : Fin 8) : node r ∈ segment ℝ s i ↔ r = 0 ∨ r = 1 := by
  constructor
  · rintro ⟨a, b, _, _, _, h⟩
    have e : a * 0 + b * 0 = (ordinate r : ℝ) := congrFun h 1
    have z : ordinate r = 0 := by simpa using e.symm
    exact (by decide : ∀ r, ordinate r = 0 → r = 0 ∨ r = 1) r z
  · rintro (rfl | rfl)
    · rw [node_outer.1]
      exact left_mem_segment _ _ _
    · rw [node_outer.2.1]
      exact right_mem_segment _ _ _

theorem node_im (r : Fin 8) : node r ∈ segment ℝ i m ↔ r = 1 ∨ r = 2 := by
  constructor
  · rintro ⟨a, b, _, _, sum, h⟩
    have x : a * 10 + b * 0 = (abscissa r : ℝ) := congrFun h 0
    have y : a * 0 + b * 10 = (ordinate r : ℝ) := congrFun h 1
    have e : (abscissa r : ℝ) + (ordinate r : ℝ) = 10 := by linarith only [x, y, sum]
    have z : abscissa r + ordinate r = 10 := by exact_mod_cast e
    exact (by decide : ∀ r, abscissa r + ordinate r = 10 → r = 1 ∨ r = 2) r z
  · rintro (rfl | rfl)
    · rw [node_outer.2.1]
      exact left_mem_segment _ _ _
    · rw [node_outer.2.2.1]
      exact right_mem_segment _ _ _

theorem node_sm (r : Fin 8) : node r ∈ segment ℝ s m ↔ r = 0 ∨ r = 2 ∨ r = 3 := by
  constructor
  · rintro ⟨a, b, _, _, _, h⟩
    have e : a * 0 + b * 0 = (abscissa r : ℝ) := congrFun h 0
    have z : abscissa r = 0 := by simpa using e.symm
    exact (by decide : ∀ r, abscissa r = 0 → r = 0 ∨ r = 2 ∨ r = 3) r z
  · rintro (rfl | rfl | rfl)
    · rw [node_outer.1]
      exact left_mem_segment _ _ _
    · rw [node_outer.2.2.1]
      exact right_mem_segment _ _ _
    · rw [node_outer.2.2.2]
      exact openSegment_subset_segment ℝ _ _ between

#print axioms node_injective
#print axioms corner
#print axioms node_outer
#print axioms rational
#print axioms vertices_eq
#print axioms vertices_card
#print axioms ordered
#print axioms bisection
#print axioms between
#print axioms node_si
#print axioms node_im
#print axioms node_sm

end
end PolyHex.HalfTemplate
