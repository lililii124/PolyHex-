import AutomaticAssembly
import SolidHex

/-!
# Assembly over an arbitrary finite family of regions

Local meshes may fill regions of different shapes. A common closed face
at each interface point certifies the geometric contacts. A point inside
a cell determines its region, so the total cell count is the sum of the
local counts. The global numbering preserves all corners.
-/
namespace PolyHex.Prescribed
open Set Cubical

structure RegionRefinement {K : Set X} {F q : ℕ} (Q : Grid K F q)
    {I : Type} (P : I → Set X) (k : ℕ) where
  size : I → ℕ
  part : ∀ i, Mesh (P i) (Fin (size i))
  regular : ∀ i, FacetGeometry.Regular (part i)
  sides : ∀ i, Pairing.Place (size i) → Quad
  labels : ∀ i, FacetGeometry.Labels (part i) (sides i)
  interfaces : Assembly.Interfaces P (localBodies part)
  base : ∀ f, ∃ i a, IsExtreme ℝ ((part i).cell a).body (Q.quad f).body
  bound : ∀ i, size i ≤ k

namespace RegionRefinement

variable {K : Set X} {F q k : ℕ} {Q : Grid K F q} {I : Type} {P : I → Set X}
  (R : RegionRefinement Q P k)

def Rational : Prop := ∀ i a u, RationalPoint (((R.part i).cell a).corner u)

abbrev Cells := Σ i, Fin (R.size i)

theorem count [Finite I] : Nat.card R.Cells ≤ Nat.card I * k := by
  classical
  letI := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Assembly.uniform_bound (J := fun i => Fin (R.size i)) k
    (fun i => by rw [Fintype.card_fin]; exact R.bound i)

section
variable (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i)
  (priv : ∀ i x, x ∈ interior (P i) → ∀ j, x ∈ P j → j = i)

def combined : Mesh K R.Cells := assemble_cubical R.part R.interfaces cover

include priv in
theorem separate : Function.Injective (fun i => ((R.combined cover).cell i).body) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ eq
  change ((R.part i).cell a).body = ((R.part j).cell b).body at eq
  obtain ⟨x,hx⟩ := (R.regular i).full a
  have inside := interior_mono ((R.part i).subset a) hx
  have hit := (R.part j).subset b (eq.subset (interior_subset hx))
  have same := priv i x inside j hit
  subst j
  have same' : a = b := (R.regular i).distinct eq
  subst b
  rfl

def renumber {H} (e : Fin H ≃ R.Cells) : Mesh K (Fin H) where
  cell := (R.combined cover).cell ∘ e
  meet := fun i j => (R.combined cover).meet (e i) (e j)
  cover := by
    intro x
    rw [(R.combined cover).cover]
    constructor
    · rintro ⟨i,h⟩
      exact ⟨e.symm i,by simp only [Function.comp_apply,Equiv.apply_symm_apply]; exact h⟩
    · rintro ⟨i,h⟩
      exact ⟨e i,h⟩

def geometric {H} (e : Fin H ≃ R.Cells) : Geometric Q H where
  mesh := R.renumber cover e
  regular := ⟨fun i => (R.regular (e i).1).full (e i).2,
    (R.separate cover priv).comp e.injective⟩
  side := fun a => R.sides (e a.1).1 ((e a.1).2,a.2)
  labels := ⟨fun i => (R.labels (e i).1).distinct (e i).2,
    fun i S => (R.labels (e i).1).listed (e i).2 S⟩
  caps := by
    intro f
    obtain ⟨i,a,h⟩ := R.base f
    let j : R.Cells := ⟨i,a⟩
    refine ⟨e.symm j,?_⟩
    change IsExtreme ℝ ((R.combined cover).cell (e (e.symm j))).body _
    rw [e.apply_symm_apply]
    exact h
end

theorem complete_count [Finite I] (d : Domain K)
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i)
    (priv : ∀ i x, x ∈ interior (P i) → ∀ j, x ∈ P j → j = i) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (R.Rational → M.Rational) ∧
      M.H = Nat.card R.Cells := by
  obtain ⟨H,⟨e⟩⟩ := Finite.exists_equiv_fin R.Cells
  obtain ⟨M,eq,h,_⟩ := (R.geometric cover priv e.symm).complete
  have card := Nat.card_congr e
  rw [Nat.card_eq_fintype_card (α := Fin H),Fintype.card_fin] at card
  refine ⟨M,M.exact d.compact,?_,eq.trans card.symm⟩
  intro rat
  exact h.mpr (fun i u => rat (e.symm i).1 (e.symm i).2 u)

theorem complete [Finite I] (d : Domain K)
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i)
    (priv : ∀ i x, x ∈ interior (P i) → ∀ j, x ∈ P j → j = i) :
    ∃ M : Output Q, ExactBoundary Q M ∧ (R.Rational → M.Rational) ∧
      M.H ≤ Nat.card I * k := by
  obtain ⟨M,outer,rat,eq⟩ := R.complete_count d cover priv
  exact ⟨M,outer,rat,eq.le.trans R.count⟩

#print axioms RegionRefinement
#print axioms Rational
#print axioms count
#print axioms combined
#print axioms separate
#print axioms renumber
#print axioms geometric
#print axioms complete_count
#print axioms complete

end RegionRefinement
end PolyHex.Prescribed
