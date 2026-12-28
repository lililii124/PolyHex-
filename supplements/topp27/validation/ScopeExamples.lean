import TOPP27Geometry
import Mathlib.Analysis.Convex.Contractible

/-! Test the input convention on the two bases discussed in the scope note. -/
open PolyHex.Prescribed

-- A reentrant corner at v₂ lies strictly inside the other three vertices.
example :
    ¬ StrictPlanar (![![0,0,0], ![2,0,0], ![1/2,1/2,0], ![0,2,0]] :
        Fin 4 → Fin 3 → ℝ) := by
  let v : Fin 4 → Fin 3 → ℝ := ![![0,0,0], ![2,0,0], ![1/2,1/2,0], ![0,2,0]]
  change ¬ StrictPlanar v
  intro hp
  obtain ⟨L,d,e₁,e₂,strict⟩ := hp.2 1
  change L (v 2) = d at e₂
  have h₀ := strict 0 (by decide) (by decide)
  have h₃ := strict 3 (by decide) (by decide)
  have rel : v 2 + v 2 + v 2 + v 2 = v 0 + v 0 + v 1 + v 3 := by
    funext i
    fin_cases i <;> norm_num [v]
  have eq := congrArg L rel
  simp only [map_add] at eq
  linarith only [h₀,h₃,e₁,e₂,eq]

-- v₁ is in the interior of the segment from v₀ to v₂.
example :
    ¬ StrictPlanar (![![0,0,0], ![1,0,0], ![2,0,0], ![0,1,0]] :
        Fin 4 → Fin 3 → ℝ) := by
  let v : Fin 4 → Fin 3 → ℝ := ![![0,0,0], ![1,0,0], ![2,0,0], ![0,1,0]]
  change ¬ StrictPlanar v
  intro hp
  obtain ⟨L,d,e₀,e₁,strict⟩ := hp.2 0
  change L (v 1) = d at e₁
  have h₂ := strict 2 (by decide) (by decide)
  have rel : v 1 + v 1 = v 0 + v 2 := by
    funext i
    fin_cases i <;> norm_num [v]
  have eq := congrArg L rel
  simp only [map_add] at eq
  linarith only [h₂,e₀,e₁,eq]
-- The obstruction survives simple connectedness. The first prism has a
-- nonconvex base. In the second, a marked point is not a corner of the base.
example :
    let P := fun a b c d : ℝ => {x : Fin 3 → ℝ |
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2 ∧ x 2 ≤ 1 ∧
        (a * x 0 + b * x 1 ≤ 2 ∨ c * x 0 + d * x 1 ≤ 2)}
    let base := fun K : Set (Fin 3 → ℝ) => K ∩ {x | x 2 = 0}
    SimplyConnectedSpace (↥(P 1 3 3 1)) ∧ ¬ Convex ℝ (base (P 1 3 3 1)) ∧
      SimplyConnectedSpace (↥(P 1 2 1 2)) ∧
      (![1,0,0] : Fin 3 → ℝ) ∈ base (P 1 2 1 2) ∧
      (![1,0,0] : Fin 3 → ℝ) ∉ (base (P 1 2 1 2)).extremePoints ℝ := by
  intro P base
  have sc (a b c d : ℝ) : SimplyConnectedSpace (↥(P a b c d)) := by
    have ne : (P a b c d).Nonempty := ⟨0,by norm_num [P]⟩
    have star : StarConvex ℝ (0 : Fin 3 → ℝ) (P a b c d) := by
      intro x hx s t hs ht he
      obtain ⟨h₀,h₁,h₂,top,cut⟩ := hx
      simp only [P,Set.mem_setOf_eq,smul_zero,zero_add,Pi.smul_apply,smul_eq_mul]
      have le : t ≤ 1 := by linarith only [hs,he]
      refine ⟨mul_nonneg ht h₀,mul_nonneg ht h₁,mul_nonneg ht h₂,?_,?_⟩
      · linarith only [le,mul_le_mul_of_nonneg_left top ht]
      · rcases cut with l | r
        · left
          linarith only [le,mul_le_mul_of_nonneg_left l ht]
        · right
          linarith only [le,mul_le_mul_of_nonneg_left r ht]
    letI : ContractibleSpace (↥(P a b c d)) := star.contractibleSpace ne
    infer_instance
  refine ⟨sc _ _ _ _,?_,sc _ _ _ _,by norm_num [base,P],?_⟩
  · intro cv
    have h₁ : (![2,0,0] : Fin 3 → ℝ) ∈ base (P 1 3 3 1) := by norm_num [base,P]
    have h₂ : (![0,2,0] : Fin 3 → ℝ) ∈ base (P 1 3 3 1) := by norm_num [base,P]
    have h := cv h₁ h₂ (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    norm_num [base,P] at h
  · intro vertex
    have h₀ : (![0,0,0] : Fin 3 → ℝ) ∈ base (P 1 2 1 2) := by norm_num [base,P]
    have h₂ : (![2,0,0] : Fin 3 → ℝ) ∈ base (P 1 2 1 2) := by norm_num [base,P]
    have mid : (![1,0,0] : Fin 3 → ℝ) ∈ openSegment ℝ ![0,0,0] ![2,0,0] := by
      refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩
      funext i
      fin_cases i <;> norm_num
    have eq := ((mem_extremePoints.mp vertex).2 _ h₀ _ h₂ mid).1
    have bad := congrFun eq 0
    norm_num at bad
