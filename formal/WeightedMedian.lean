import WeightedCut
import ConeGrid

/-!
# The two triangular halves of a mixed triangle

The singleton occupies slot zero. Slot one or two is chosen as the
outer endpoint. The split is a stellar subdivision supported on the
other two slots and is allowed to be off the Euclidean midpoint.
-/
namespace PolyHex.WeightedTriangle
open Set Cubical Prescribed StellarMap Rational
noncomputable section
abbrev Triple := Fin 3 → X
abbrev Weights := Fin 3 → ℝ

def tip (b : Bool) : Fin 3 := if b then 2 else 1
def bary (w : Weights) : Weights := ![0,w 1 / (w 1+w 2),w 2 / (w 1+w 2)]
def split (v : Triple) (w : Weights) := cut (v 1) (v 2) (w 1) (w 2)
def part (v : Triple) (w : Weights) (b : Bool) : Triple := ![v 0,v (tip b),split v w]
def weights (w : Weights) (b : Bool) : Weights := ![w 0,w (tip b),(w 1+w 2)/2]
def seam (v : Triple) (w : Weights) := cut (v 0) (split v w) (w 0) ((w 1+w 2)/2)

variable {v : Triple} {w : Weights} (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)

theorem bary_value (v : Triple) (w : Weights) : evaluate v (bary w) = split v w := by
  rw [evaluate_apply,Fin.sum_univ_three]
  change (0:ℝ) • v 0 + _ + _ = _
  rw [zero_smul,zero_add]
  rfl

include hw in
theorem bary_pos (b) : 0 < bary w (tip b) := by
  cases b
  · exact div_pos (hw 1) (add_pos (hw 1) (hw 2))
  · exact div_pos (hw 2) (add_pos (hw 1) (hw 2))

include hw in
theorem bary_mem : bary w ∈ stdSimplex ℝ (Fin 3) := by
  constructor
  · intro j
    fin_cases j
    · exact le_rfl
    · exact (bary_pos hw false).le
    · exact (bary_pos hw true).le
  · rw [Fin.sum_univ_three]
    change (0:ℝ) + _ + _ = _
    rw [zero_add]
    exact cut_sum (hw 1) (hw 2)

include hw in
theorem weights_pos (b i) : 0 < weights w b i := by
  fin_cases i
  · exact hw 0
  · exact hw (tip b)
  · exact half_pos (add_pos (hw 1) (hw 2))

theorem weights_rat (rw : Coords w) (b) : Coords (weights w b) := by
  intro i
  fin_cases i
  · exact rw 0
  · exact rw (tip b)
  · exact ((rw 1).add (rw 2)).div (show Scalar 2 from ⟨2,by norm_num⟩)

theorem part_rat (rv : ∀ i, RationalPoint (v i)) (rw : Coords w) (b i) :
    RationalPoint (part v w b i) := by
  fin_cases i
  · exact rv 0
  · exact rv (tip b)
  · exact cut_rat (rv 1) (rv 2) (rw 1) (rw 2)

def order (b : Bool) : Fin 3 ↪ Fin 3 :=
  ⟨![0,tip b,tip (!b)],(by decide : ∀ t : Bool, ∀ i j : Fin 3,
    ![0,tip t,tip (!t)] i = ![0,tip t,tip (!t)] j → i = j) b⟩

theorem ordered (v : Triple) (w : Weights) (b) :
    part v w b = replaced v (bary w) (tip (!b)) ∘ order b := by
  funext i
  cases b <;> fin_cases i <;> simp [part,order,replaced,tip,bary_value]

include hv hw in
theorem part_indep (b) : AffineIndependent ℝ (part v w b) := by
  rw [ordered]
  exact AffineIndependent.comp_embedding _ (child_independent hv (bary_mem hw) (bary_pos hw _))

include hw in
theorem part_eq (v : Triple) (b) : Tri (part v w b) = child v (bary w) (tip (!b)) := by
  rw [Tri,ordered,range_comp,child_hull v (bary_mem hw) (bary_pos hw _),
    (Finite.surjective_of_injective (order b).injective).range_eq,image_univ]

include hw in
theorem part_cover (v : Triple) : (⋃ b, Tri (part v w b)) = Tri v := by
  rw [Tri,← cover_hull v (bary_mem hw)]
  ext x
  simp only [mem_iUnion,part_eq hw]
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,bary_pos hw (!b),h⟩
  · rintro ⟨i,hi,h⟩
    fin_cases i
    · exact (lt_irrefl (0:ℝ) hi).elim
    · exact ⟨true,h⟩
    · exact ⟨false,h⟩

include hv hw in
theorem part_inter :
    Tri (part v w false) ∩ Tri (part v w true) = segment ℝ (v 0) (split v w) := by
  rw [part_eq hw,part_eq hw,shared_vertices hv (bary_mem hw)
    (bary_pos hw _) (bary_pos hw _) (by decide),← convexHull_pair]
  apply congrArg (convexHull ℝ)
  change replaced v (bary w) 2 '' ({1}ᶜ : Set (Fin 3)) = _
  have eq : ({1}ᶜ : Set (Fin 3)) = {0,2} := by ext j; fin_cases j <;> decide
  rw [eq,image_insert_eq,image_singleton]
  simp [replaced,bary_value]

#print axioms bary_value
#print axioms bary_pos
#print axioms bary_mem
#print axioms weights_pos
#print axioms weights_rat
#print axioms part_rat
#print axioms ordered
#print axioms part_indep
#print axioms part_eq
#print axioms part_cover
#print axioms part_inter
end
end PolyHex.WeightedTriangle
