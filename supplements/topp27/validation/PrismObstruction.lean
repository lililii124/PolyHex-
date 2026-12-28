import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Two local obstructions to extending the input conventions while keeping
the geometric requirements on the output. No hypothesis about a
numbering, the number of cells or their face lattices is needed.
-/

namespace PolyHex.ScopeTests

abbrev Pt := Fin 3 → ℝ

def prism (a b c d : ℝ) : Set Pt := {x |
  0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
  (a * x 0 + b * x 1 ≤ 2 ∨ c * x 0 + d * x 1 ≤ 2)}

def bottom (K : Set Pt) := K ∩ {x | x 2 = 0}

/-- Radial contraction works on both branches of the disjunction. -/
theorem prism_simply_connected (a b c d : ℝ) :
    SimplyConnectedSpace (↥(prism a b c d)) := by
  have ne : (prism a b c d).Nonempty := ⟨0,by norm_num [prism]⟩
  have star : StarConvex ℝ (0 : Pt) (prism a b c d) := by
    intro x hx s t hs ht he
    obtain ⟨h₀,h₁,h₂,top,cut⟩ := hx
    simp only [prism,Set.mem_setOf_eq,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul]
    have le : t ≤ 1 := by linarith only [hs,he]
    refine ⟨mul_nonneg ht h₀,mul_nonneg ht h₁,mul_nonneg ht h₂,?_,?_⟩
    · linarith only [le,mul_le_mul_of_nonneg_left top ht]
    · rcases cut with l | r
      · left
        linarith only [le,mul_le_mul_of_nonneg_left l ht]
      · right
        linarith only [le,mul_le_mul_of_nonneg_left r ht]
  letI : ContractibleSpace (↥(prism a b c d)) := star.contractibleSpace ne
  infer_instance

/-- A convex cell contained in the solid cannot even contain this whole base. -/
theorem concave_obstruction :
    ¬ ∃ C : Finset (Set Pt),
      (∀ x, x ∈ prism 1 3 3 1 ↔ ∃ A ∈ C, x ∈ A) ∧
      (∀ A ∈ C, Convex ℝ A) ∧
      ∃ A ∈ C, bottom (prism 1 3 3 1) ⊆ A := by
  rintro ⟨C,cover,convex,A,hA,whole⟩
  have h₁ : (![2,0,0] : Pt) ∈ A := whole (by norm_num [prism,bottom])
  have h₂ : (![0,2,0] : Pt) ∈ A := whole (by norm_num [prism,bottom])
  have mid := convex A hA h₁ h₂ (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have bad := (cover _).mpr ⟨A,hA,mid⟩
  norm_num [prism] at bad

/-- A marked point of a preserved base that is a vertex of any cell
must be an extreme point of the base, including at a many-cell junction. -/
theorem marked_vertex {C : Finset (Set Pt)} {S : Set Pt} {x : Pt}
    (meet : ∀ A ∈ C, ∀ D ∈ C, IsExtreme ℝ A (A ∩ D))
    (whole : ∃ A ∈ C, S ⊆ A) (hx : x ∈ S)
    (vertex : ∃ D ∈ C, x ∈ D.extremePoints ℝ) : x ∈ S.extremePoints ℝ := by
  obtain ⟨A,hA,hSA⟩ := whole
  obtain ⟨D,hD,hxD⟩ := vertex
  have hi : x ∈ (A ∩ D).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset Set.inter_subset_right
      ⟨⟨hSA hx,extremePoints_subset hxD⟩,hxD⟩
  have ha := (meet A hA D hD).extremePoints_subset_extremePoints hi
  exact inter_extremePoints_subset_extremePoints_of_subset hSA ⟨hx,ha⟩

/-- Assigning the marked collinear point to a different cell cannot work. -/
theorem straight_obstruction :
    ¬ ∃ C : Finset (Set Pt),
      (∀ A ∈ C, ∀ D ∈ C, IsExtreme ℝ A (A ∩ D)) ∧
      (∃ A ∈ C, bottom (prism 1 2 1 2) ⊆ A) ∧
      ∃ D ∈ C, (![1,0,0] : Pt) ∈ D.extremePoints ℝ := by
  rintro ⟨C,meet,whole,vertex⟩
  have corner := marked_vertex meet whole (by norm_num [bottom,prism]) vertex
  have h₀ : (![0,0,0] : Pt) ∈ bottom (prism 1 2 1 2) := by norm_num [bottom,prism]
  have h₂ : (![2,0,0] : Pt) ∈ bottom (prism 1 2 1 2) := by norm_num [bottom,prism]
  have mid : (![1,0,0] : Pt) ∈ openSegment ℝ ![0,0,0] ![2,0,0] := by
    refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
    funext i
    fin_cases i <;> norm_num
  have eq := ((mem_extremePoints.mp corner).2 _ h₀ _ h₂ mid).1
  have bad := congrFun eq 0
  norm_num at bad

#print axioms prism_simply_connected
#print axioms concave_obstruction
#print axioms marked_vertex
#print axioms straight_obstruction
end PolyHex.ScopeTests
