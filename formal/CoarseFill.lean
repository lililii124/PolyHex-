import CoarseMesh
import PeakNeighbor

/-!
# Assembly over the actual pyramid and tetrahedron partition

A proposed local fill only needs to identify its own geometric cells
and match their traces. The coarse partition, private points between
regions, facet multiplicities, global numbering and the global estimate
are consequences of the preceding results.
-/
namespace PolyHex.Prescribed
open Set Cubical
variable {K : Set X} {F q T U k : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X}

namespace Peaks

/-- One local hex mesh per actual convex region. The region with index
    inl f keeps the entire prescribed quadrilateral f as one cell face. -/
structure Blocks (p : Peaks r univ z) (k : ℕ) where
  size : p.Index → ℕ
  part : ∀ i, Mesh (p.region i) (Fin (size i))
  regular : ∀ i, FacetGeometry.Regular (part i)
  sides : ∀ i, Pairing.Place (size i) → Quad
  labels : ∀ i, FacetGeometry.Labels (part i) (sides i)
  interfaces : Assembly.Interfaces p.region (localBodies part)
  base : ∀ f, ∃ a, IsExtreme ℝ ((part (.inl f)).cell a).body (Q.quad f).body
  bound : ∀ i, size i ≤ k
  rational : Q.Rational → r.Rational → ∀ i a u, RationalPoint (((part i).cell a).corner u)

namespace Blocks
variable {p : Peaks r univ z} (B : p.Blocks k)

abbrev Cells := Σ i, Fin (B.size i)

def combined : Mesh K B.Cells := assemble_cubical B.part B.interfaces p.cover

theorem separate : Function.Injective (fun i => (B.combined.cell i).body) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change ((B.part i).cell a).body = ((B.part j).cell b).body at eq
  obtain ⟨x,hx⟩ := (B.regular i).full a
  have inside := interior_mono ((B.part i).subset a) hx
  have hit := (B.part j).subset b (eq.subset (interior_subset hx))
  have same := p.private_point i x inside j hit
  subst j
  have same' : a = b := (B.regular i).distinct eq
  subst b
  rfl

theorem count : Nat.card B.Cells ≤ Nat.card p.Index * k := by
  classical
  letI := Fintype.ofFinite p.Index
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Assembly.uniform_bound (J:=fun i => Fin (B.size i)) k
    (fun i => by rw [Fintype.card_fin]; exact B.bound i)

def renumber {H} (e : Fin H ≃ B.Cells) : Mesh K (Fin H) where
  cell := B.combined.cell ∘ e
  meet := fun i j => B.combined.meet (e i) (e j)
  cover := by
    intro x
    rw [B.combined.cover]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨e.symm i,by simp only [Function.comp_apply,Equiv.apply_symm_apply]; exact h⟩
    · rintro ⟨i,h⟩
      exact ⟨e i,h⟩

def geometric {H} (e : Fin H ≃ B.Cells) : Geometric Q H where
  mesh := B.renumber e
  regular := ⟨fun i => (B.regular (e i).1).full (e i).2, B.separate.comp e.injective⟩
  side := fun a => B.sides (e a.1).1 ((e a.1).2,a.2)
  labels := ⟨fun i => (B.labels (e i).1).distinct (e i).2,
    fun i S => (B.labels (e i).1).listed (e i).2 S⟩
  caps := by
    intro f
    obtain ⟨a,h⟩ := B.base f
    let j : B.Cells := ⟨.inl f,a⟩
    refine ⟨e.symm j,?_⟩
    change IsExtreme ℝ (B.combined.cell (e (e.symm j))).body _
    rw [e.apply_symm_apply]
    exact h

include B in
theorem complete (d : Domain K) : ∃ M : Output Q, ExactBoundary Q M ∧
    (Q.Rational → r.Rational → M.Rational) ∧ M.H ≤ Nat.card p.Index * k := by
  obtain ⟨H,⟨e⟩⟩ := Finite.exists_equiv_fin B.Cells
  obtain ⟨M,eq,h,_⟩ := (B.geometric e.symm).complete
  have card := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α:=Fin H),Fintype.card_fin] at card
  refine ⟨M,M.exact d.compact,?_,by rw [eq,← card]; exact B.count⟩
  intro rq rt
  exact h.mpr (fun i u => B.rational rq rt (e.symm i).1 (e.symm i).2 u)

#print axioms combined
#print axioms separate
#print axioms count
#print axioms renumber
#print axioms geometric
#print axioms complete

end Blocks
end Peaks
end PolyHex.Prescribed
