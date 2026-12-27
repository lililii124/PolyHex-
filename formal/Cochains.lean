import Prescribed
import Routing
import Marks

/-!
From continuous singular boundary parity to compatible local vertex labels.
The list of geometric triangle rows and the marked tree are supplied here.
Their geometric construction is separate from their use.
-/

namespace PolyHex.Prescribed
open Cubical Parity TriangleSystem
local infixl:65 " ⊕₂ " => addBit
variable {K : Set Cubical.X} {F q m n d : ℕ}
variable {U : Fin m → Fin n → Bool} {D : Fin m → Fin d → Bool}
variable {O : Fin m → Fin q → Bool}

def Around (ψ : Cubical.X → Cubical.X → Bool) (x y z : Cubical.X) : Prop :=
  (ψ x y ⊕₂ ψ y z) ⊕₂ ψ z x = false

def Labels (ψ : Cubical.X → Cubical.X → Bool) (s : Set Cubical.X)
    (l : Cubical.X → Bool) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ψ x y = l x ⊕₂ l y

/-- A set of simplex vertices. Every three distinct points are represented
    in the triangle table in at least one orientation and cyclic order. -/
def Patch (G : Data K U D O) (s : Set Cubical.X) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → y ≠ z → z ≠ x →
    ∃ i, let t := G.row i
         (t.x,t.y,t.z) = (x,y,z) ∨ (t.x,t.y,t.z) = (z,x,y) ∨
         (t.x,t.y,t.z) = (y,z,x) ∨ (t.x,t.y,t.z) = (z,y,x) ∨
         (t.x,t.y,t.z) = (x,z,y) ∨ (t.x,t.y,t.z) = (y,x,z)

structure Cochain (G : Data K U D O) where
  val : Fin n → Bool
  eval : Cubical.X → Cubical.X → Bool
  eqs : ∀ i, dot (U i) val = Boundary.rhs O i
  symm : ∀ x y, eval x y = eval y x
  loop : ∀ x, eval x x = false
  physical : ∀ e x y, Joins (G.endpoints e) x y → eval x y = value val e
  zero : ∀ i, let t := G.row i
              Around eval t.x t.y t.z

variable {G : Data K U D O}

theorem make_cochain (Q : Grid K F q) (h : Conditions Q) (closed : IsClosed K)
    (G : Data K U D O) (same : G.original = Q.edges) (uniq : UniqueEdges G)
    (ne : ∀ e, (G.endpoints e).1 ≠ (G.endpoints e).2) : Nonempty (Cochain G) := by
  have even : Singular.EvenBoundaries K G.original := same.symm ▸ ((Q.translation closed).mp h).2
  obtain ⟨p,eq,cycles⟩ := Singular.solution_of_even G even
  refine ⟨⟨p,realize G p,eq,realize_symm G p,?_,fun _ _ _ h => realize_edge G uniq p h,?_⟩⟩
  · intro x
    cases hv : realize G p x x with
    | false => rfl
    | true =>
      obtain ⟨e,join,_⟩ := (realize_true G p x x).mp hv
      have eq : G.endpoints e = (x,x) := join.elim id id
      exact (ne e (by rw [eq])).elim
  · intro i
    let t := G.row i
    change Around (realize G p) t.x t.y t.z
    unfold Around
    rw [realize_edge G uniq p t.hxy,realize_edge G uniq p t.hyz,realize_edge G uniq p t.hzx]
    exact cycles i

namespace Cochain
variable (c : Cochain G)

theorem original_one (e : Fin q) :
    c.eval (G.original e).1 (G.original e).2 = true :=
  c.physical (original e) _ _ (Or.inl rfl)

theorem diagonal_zero (j : Fin d) :
    c.eval (G.endpoints (diagonal j)).1 (G.endpoints (diagonal j)).2 = false :=
  c.physical (diagonal j) _ _ (Or.inl rfl)

private theorem rotate {x y z} (h : Around c.eval x y z) : Around c.eval y z x :=
  (by decide : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ c = false → (b ⊕₂ c) ⊕₂ a = false) _ _ _ h

private theorem reverse {x y z} (h : Around c.eval x y z) : Around c.eval z y x := by
  unfold Around
  rw [c.symm z y,c.symm y x,c.symm x z]
  exact (by decide : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ c = false → (b ⊕₂ a) ⊕₂ c = false) _ _ _ h

theorem closes {s} (hs : Patch G s) (x) (hx : x ∈ s) (y) (hy : y ∈ s) (z) (hz : z ∈ s) :
    Around c.eval x y z := by
  have twice (a b) : Around c.eval a a b := by
    unfold Around
    rw [c.loop,c.symm b a]
    cases c.eval a b <;> rfl
  by_cases xy : x = y
  · subst y; exact twice x z
  by_cases yz : y = z
  · subst z; exact c.rotate (c.rotate (twice y x))
  by_cases zx : z = x
  · subst z; exact c.rotate (twice x y)
  obtain ⟨i,t⟩ := hs x hx y hy z hz xy yz zx
  have h := c.zero i
  dsimp only at t h
  simp only [Prod.mk.injEq] at t
  rcases t with e|e|e|e|e|e <;> rw [e.1,e.2.1,e.2.2] at h
  · exact h
  · exact c.rotate h
  · exact c.rotate (c.rotate h)
  · exact c.reverse h
  · exact c.rotate (c.rotate (c.reverse h))
  · exact c.rotate (c.reverse h)

theorem local_labels {s} (hs : Patch G s) (o) (ho : o ∈ s) (seed : Bool) :
    ∃ l, l o = seed ∧ Labels c.eval s l := by
  refine ⟨fun x => seed ⊕₂ c.eval o x,?_,?_⟩
  · dsimp only; rw [c.loop]; cases seed <;> rfl
  · intro x hx y hy
    have h := c.closes hs o ho x hx y hy
    unfold Around at h
    rw [c.symm y o] at h
    exact (by decide : ∀ a b c t : Bool,
      (a ⊕₂ b) ⊕₂ c = false → b = (t ⊕₂ a) ⊕₂ (t ⊕₂ c)) _ _ _ seed h

theorem traces {s t} {l r} (hl : Labels c.eval s l) (hr : Labels c.eval t r)
    (h : (s ∩ t).Nonempty) : ∃ a : Bool, ∀ x ∈ s ∩ t, r x = l x ⊕₂ a := by
  obtain ⟨o,ho,ht⟩ := h
  refine ⟨l o ⊕₂ r o,?_⟩
  rintro x ⟨hx,hy⟩
  exact (by decide : ∀ a b c d : Bool,
    a ⊕₂ b = c ⊕₂ d → d = b ⊕₂ (a ⊕₂ c)) _ _ _ _
    ((hl o ho x hx).symm.trans (hr o ht x hy))

end Cochain

theorem route_for_input (Q : Grid K F q) (h : Conditions Q)
    (t : Routing.Tree) (leaves : t.marked = F) :
    (Routing.route t 0).pending = none ∧
    Routing.Pairing t (F/2) (Routing.route t 0).done := by
  have parity := h.1
  exact Routing.route_even t (F/2) (by omega)

#print axioms make_cochain
#print axioms Cochain.original_one
#print axioms Cochain.diagonal_zero
#print axioms Cochain.closes
#print axioms Cochain.local_labels
#print axioms Cochain.traces
#print axioms route_for_input

end PolyHex.Prescribed
