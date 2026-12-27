import Template
import HexCertificate

/-!
# Five strictly convex quadrilaterals in the reference half triangle

The four consecutive turns supply the supporting inequalities of a
vertical prism. Certifying its bottom face also certifies that the open
diagonals intersect and that the vertices and sides are extreme.
-/

namespace PolyHex.HalfTemplate
open Cubical HexSupport
open Template (P turn)
noncomputable section

def embed : P →ₗ[ℝ] X where
  toFun p := ![p.1, p.2, 0]
  map_add' p q := by funext j; fin_cases j <;> simp
  map_smul' a p := by funext j; fin_cases j <;> simp

theorem embed_injective : Function.Injective embed := by
  intro p q h
  exact Prod.ext (congrFun h 0) (congrFun h 1)

def s : X := embed (0, 0)
def i : X := embed (10, 0)
def m : X := embed (0, 10)
def d : X := embed (0, 5)

def tile : Fin 5 → Template.Tile :=
  ![.core, .bottom, .slant, .upper, .lower]

def tileIndex : Template.Tile → Fin 5
  | .core => 0
  | .bottom => 1
  | .slant => 2
  | .upper => 3
  | .lower => 4

theorem tile_bijective : Function.Bijective tile := by
  have left : Function.LeftInverse tileIndex tile := by intro k; fin_cases k <;> rfl
  have right : Function.RightInverse tileIndex tile := by intro k; cases k <;> rfl
  exact ⟨left.injective, right.surjective⟩

def vertex (k : Fin 5) : Fin 4 → P :=
  let q := Template.quad (tile k)
  ![q.a, q.b, q.c, q.d]

theorem strict (k : Fin 5) (j : Fin 4) :
    0 < turn (vertex k j) (vertex k (j+1)) (vertex k (j+2)) := by
  obtain ⟨eq, pos⟩ := Template.strict_turns (tile k)
  rw [← eq, Template.Quad.minimumTurn, lt_min_iff, lt_min_iff, lt_min_iff] at pos
  fin_cases j
  · exact pos.1.1
  · exact pos.1.2
  · exact pos.2.1
  · exact pos.2.2

theorem strict_other (k : Fin 5) (j t : Fin 4) (h : ¬ (t = j ∨ t = j+1)) :
    0 < turn (vertex k j) (vertex k (j+1)) (vertex k t) := by
  rcases (by decide : ∀ j t : Fin 4, ¬ (t = j ∨ t = j+1) → t = j+2 ∨ t = j+3) j t h with
    eq | eq
  · rw [eq]
    exact strict k j
  · have cyclic (a b c : P) : turn a b c = turn c a b := by unfold turn; ring
    have h' := strict k (j+3)
    rw [(by decide : ∀ j : Fin 4, j+3+1 = j) j, (by decide : ∀ j : Fin 4, j+3+2 = j+1) j] at h'
    rw [eq, cyclic]
    exact h'

private def prism (p : Fin 4 → P) : Corner → X :=
  stack (embed ∘ p) (fun j => ![(p j).1, (p j).2, 1])

private def cut (a b : P) : X →ₗ[ℝ] ℝ :=
  (b.1-a.1) • LinearMap.proj 1 - (b.2-a.2) • LinearMap.proj 0

private theorem cut_eval (p : Fin 4 → P) (a b : P) (u : Corner) :
    cut a b (prism p u) - cut a b (embed a) = turn a b (p (index u)) := by
  have eval (x : X) : cut a b x = (b.1-a.1) * x 1 - (b.2-a.2) * x 0 := rfl
  rw [eval, eval]
  have eq : prism p u 1 = (p (index u)).2 ∧ prism p u 0 = (p (index u)).1 := by
    unfold prism stack
    split <;> exact ⟨rfl, rfl⟩
  rw [eq.1, eq.2]
  change _ - ((b.1-a.1) * a.2 - (b.2-a.2) * a.1) = _
  unfold turn
  ring

private def edgeStart : Fin 4 → Fin 4 := ![3,1,0,2]

private theorem on_lateral : ∀ f : Fin 4, ∀ u : Corner,
    On f.castSucc.castSucc u ↔ index u = edgeStart f ∨ index u = edgeStart f + 1 := by
  decide

private theorem prism_planes (k : Fin 5) : Nonempty (Planes (prism (vertex k))) := by
  let p := vertex k
  let z : X →ₗ[ℝ] ℝ := LinearMap.proj 2
  have height (u : Corner) : z (prism p u) = if u.2.2 then 1 else 0 := by
    unfold prism stack
    split <;> rfl
  have row (f : Fin 6) : ∃ F : X →ₗ[ℝ] ℝ, ∃ c : ℝ,
      (∀ u, On f u → F (prism p u) = c) ∧ (∀ u, ¬ On f u → c < F (prism p u)) := by
    by_cases lo : f = 4
    · subst f
      refine ⟨z, 0, ?_, ?_⟩
      · intro u hu
        rw [height, if_neg ((by decide : ∀ u, On 4 u → u.2.2 ≠ true) u hu)]
      · intro u hu
        rw [height, if_pos ((by decide : ∀ u, ¬ On 4 u → u.2.2 = true) u hu)]
        exact zero_lt_one
    by_cases hi : f = 5
    · subst f
      refine ⟨-z, -1, ?_, ?_⟩
      · intro u hu
        rw [LinearMap.neg_apply, height, if_pos ((by decide : ∀ u, On 5 u → u.2.2 = true) u hu)]
      · intro u hu
        rw [LinearMap.neg_apply, height, if_neg ((by decide : ∀ u, ¬ On 5 u → u.2.2 ≠ true) u hu)]
        exact neg_lt_neg zero_lt_one
    obtain ⟨g, rfl⟩ := (by decide : ∀ f : Fin 6, f ≠ 4 → f ≠ 5 →
      ∃ g : Fin 4, f = g.castSucc.castSucc) f lo hi
    let j := edgeStart g
    let F := cut (p j) (p (j+1))
    refine ⟨F, F (embed (p j)), ?_, ?_⟩
    · intro u hu
      apply sub_eq_zero.mp
      unfold F
      rw [cut_eval]
      rcases (on_lateral g u).mp hu with a | a
      · rw [a]
        simp [j, turn]
      · rw [a]
        simp [j, turn, mul_comm]
    · intro u hu
      apply sub_pos.mp
      unfold F
      rw [cut_eval]
      exact strict_other k j _ (mt (on_lateral g u).mpr hu)
  choose F c eq pos using row
  exact ⟨⟨F, c, eq, pos⟩⟩

def quad (k : Fin 5) : Prescribed.Quad := (Classical.choice (prism_planes k)).quad 4

theorem quad_v (k : Fin 5) (j : Fin 4) : (quad k).v j = embed (vertex k j) := by
  fin_cases j <;> rfl

theorem quad_vertices (k : Fin 5) :
    Set.range (quad k).v = embed '' (Template.quad (tile k)).vertices := by
  have eq : (quad k).v = embed ∘ vertex k := funext (quad_v k)
  rw [eq, Set.range_comp]
  apply congrArg (Set.image embed)
  ext x
  simp only [Set.mem_range, Template.Quad.vertices, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩

theorem quad_body (k : Fin 5) : (quad k).body = embed '' Template.cell (tile k) := by
  rw [Prescribed.Quad.body, quad_vertices, Template.cell_hull, LinearMap.image_convexHull]

#print axioms embed_injective
#print axioms tile_bijective
#print axioms strict
#print axioms strict_other
#print axioms quad
#print axioms quad_v
#print axioms quad_vertices
#print axioms quad_body

end
end PolyHex.HalfTemplate
