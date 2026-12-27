import Parity
import Mathlib.Order.Zorn

/-!
# Extension of partial linear functionals on a space of bits

Points in a consistent graph encode a vector and a prescribed bit. The
graph can be infinite. Extend it by one coset, then apply the maximal
principle. No dimension or finiteness hypothesis is used.
-/
namespace PolyHex.BitExtension
open Parity Set
local infixl:65 " ⊕₂ " => addBit

abbrev Vec (ι : Type) := ι → Bool
variable {ι : Type}
def plus (x y : Vec ι) : Vec ι := fun i => x i ⊕₂ y i
def nilVec : Vec ι := fun _ => false

structure Good (G : Set (Vec ι × Bool)) : Prop where
  base : (nilVec,false) ∈ G
  closed : ∀ {x y b c}, (x,b) ∈ G → (y,c) ∈ G → (plus x y,b ⊕₂ c) ∈ G
  sound : ∀ {b}, (nilVec,b) ∈ G → b = false

theorem Good.unique {G : Set (Vec ι × Bool)} (h : Good G) {x a b}
    (u : (x,a) ∈ G) (v : (x,b) ∈ G) : a = b := by
  have m := h.closed u v
  have eq : plus x x = nilVec := by
    funext i
    exact (by decide : ∀ t : Bool, t ⊕₂ t = false) (x i)
  rw [eq] at m
  exact (by decide : ∀ a b : Bool, a ⊕₂ b = false → a = b) a b (h.sound m)

def stretch (G : Set (Vec ι × Bool)) (w : Vec ι) : Set (Vec ι × Bool) :=
  {p | p ∈ G ∨ (plus p.1 w,p.2) ∈ G}

theorem extend_one {G : Set (Vec ι × Bool)} (h : Good G) (w : Vec ι)
    (fresh : ∀ b, (w,b) ∉ G) : Good (stretch G w) := by
  refine ⟨Or.inl h.base,?_,?_⟩
  · intro x y b c u v
    change (plus x y,b ⊕₂ c) ∈ G ∨ (plus (plus x y) w,b ⊕₂ c) ∈ G
    rcases u with u|u <;> rcases v with v|v
    · exact Or.inl (h.closed u v)
    · have eq : plus (plus x y) w = plus x (plus y w) := by
        funext i
        exact (by decide : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ c = a ⊕₂ (b ⊕₂ c)) (x i) (y i) (w i)
      exact Or.inr (eq.symm ▸ h.closed u v)
    · have eq : plus (plus x y) w = plus (plus x w) y := by
        funext i
        exact (by decide : ∀ a b c : Bool, (a ⊕₂ b) ⊕₂ c = (a ⊕₂ c) ⊕₂ b) (x i) (y i) (w i)
      exact Or.inr (eq.symm ▸ h.closed u v)
    · have eq : plus x y = plus (plus x w) (plus y w) := by
        funext i
        exact (by decide : ∀ a b c : Bool, a ⊕₂ b = (a ⊕₂ c) ⊕₂ (b ⊕₂ c)) (x i) (y i) (w i)
      exact Or.inl (eq.symm ▸ h.closed u v)
  · rintro b (u|u)
    · exact h.sound u
    · exact (fresh b u).elim

theorem maximal_graph (G : Set (Vec ι × Bool)) (h : Good G) :
    ∃ M, G ⊆ M ∧ Maximal Good M := by
  refine zorn_subset_nonempty {M | Good M} ?_ G h
  intro C valid chain ne
  refine ⟨⋃₀ C,?_,fun s hs _ hp => mem_sUnion.mpr ⟨s,hs,hp⟩⟩
  obtain ⟨s,hs⟩ := ne
  refine ⟨mem_sUnion.mpr ⟨s,hs,(show Good s from valid hs).base⟩,?_,?_⟩
  · intro x y b c u v
    obtain ⟨r,hr,pr⟩ := mem_sUnion.mp u
    obtain ⟨t,ht,pt⟩ := mem_sUnion.mp v
    obtain ⟨a,ha,ra,ta⟩ := chain.directedOn r hr t ht
    exact mem_sUnion.mpr ⟨a,ha,(show Good a from valid ha).closed (ra pr) (ta pt)⟩
  · intro b u
    obtain ⟨r,hr,pr⟩ := mem_sUnion.mp u
    exact (show Good r from valid hr).sound pr

theorem extend (G : Set (Vec ι × Bool)) (h : Good G) :
    ∃ f : Vec ι → Bool, (∀ x b, (x,b) ∈ G → f x = b) ∧
      f nilVec = false ∧ ∀ x y, f (plus x y) = f x ⊕₂ f y := by
  obtain ⟨M,sub,m⟩ := maximal_graph G h
  have all (w : Vec ι) : ∃ b, (w,b) ∈ M := by
    by_contra! fresh
    have eq := m.eq_of_subset (extend_one m.1 w fresh) (fun _ h => Or.inl h)
    have self : plus w w = nilVec := by
      funext i
      exact (by decide : ∀ b : Bool, b ⊕₂ b = false) (w i)
    have inside : (w,false) ∈ stretch M w := Or.inr (show (plus w w,false) ∈ M by
      rw [self]; exact m.1.base)
    exact fresh false (eq.symm ▸ inside)
  choose f hf using all
  exact ⟨f,fun x _ u => m.1.unique (hf x) (sub u),m.1.unique (hf _) m.1.base,
    fun x y => m.1.unique (hf _) (m.1.closed (hf x) (hf y))⟩

#print axioms Good.unique
#print axioms extend_one
#print axioms maximal_graph
#print axioms extend

end PolyHex.BitExtension
