import PieceSkin
import MirrorTetTemplates
import WeightedTransport

/-!
# Four ordered face prescriptions and the chart weights of a 2+2 tetrahedron

An exchange on the second zero edge equates the first two singleton
ratios. The two other singleton ratios can be chosen independently.
-/
namespace PolyHex.LocalSplit
open RealWeights
open Prescribed (HexFilling RationalPoint)
open MirrorTet (sourceSlot factor unitWeights)
noncomputable section

def PairRat (e : Weights.Pair Positive) : Prop := Rational.Scalar e.a.val ∧ Rational.Scalar e.b.val

structure PieceRat (p : PieceR) : Prop where
  e : PairRat p.e
  g : PairRat p.g
  overE : PairRat p.overE
  overG : PairRat p.overG

def chartWeights (p : PieceR) : Fin 4 → ℝ := ![p.e.a.val,p.e.b.val,p.g.a.val,p.g.b.val]

def singletons (p : PieceR) : Fin 3 → ℝ :=
  ![p.overE.a.val / p.g.a.val, p.overG.a.val / p.e.a.val, p.overG.b.val / p.e.b.val]

def faceWeights (p : PieceR) : Fin 4 → Fin 3 → ℝ :=
  ![![p.overE.a.val,p.e.a.val,p.e.b.val],![p.overE.b.val,p.e.a.val,p.e.b.val],
    ![p.overG.a.val,p.g.a.val,p.g.b.val],![p.overG.b.val,p.g.a.val,p.g.b.val]]

def target (v : Tet) (k : Fin 4) := ![v (sourceSlot k 0),v (sourceSlot k 1),v (sourceSlot k 2)]

theorem target_eq (v : Tet) (k : Fin 4) : target v k = v ∘ sourceSlot k := by
  funext t
  fin_cases t <;> rfl

theorem chart_pos (p : PieceR) (i) : 0 < chartWeights p i := by
  fin_cases i
  · exact p.e.a.property
  · exact p.e.b.property
  · exact p.g.a.property
  · exact p.g.b.property

theorem singletons_pos (p : PieceR) (i) : 0 < singletons p i := by
  fin_cases i
  · exact div_pos p.overE.a.property p.g.a.property
  · exact div_pos p.overG.a.property p.e.a.property
  · exact div_pos p.overG.b.property p.e.b.property

theorem PieceRat.chart {p} (h : PieceRat p) : Rational.Coords (chartWeights p) := by
  intro i
  fin_cases i
  · exact h.e.1
  · exact h.e.2
  · exact h.g.1
  · exact h.g.2

theorem PieceRat.ratios {p} (h : PieceRat p) : Rational.Coords (singletons p) := by
  intro i
  fin_cases i
  · exact h.overE.1.div h.g.1
  · exact h.overG.1.div h.e.1
  · exact h.overG.2.div h.e.2

theorem target_independent {v : Tet} (hv : AffineIndependent ℝ v) (k : Fin 4) :
    AffineIndependent ℝ (target v k) := by
  rw [target_eq]
  exact hv.comp_embedding (⟨sourceSlot k,(by decide : ∀ k a b,
    sourceSlot k a = sourceSlot k b → a = b) k⟩ : Fin 3 ↪ Fin 4)

theorem compatibility (p : PieceR) (ex : ratio p.g p.overE) (k i) :
    unitWeights (singletons p (factor k)) i * chartWeights p (sourceSlot k i) =
      faceWeights p k i := by
  fin_cases k <;> fin_cases i <;> simp [unitWeights,singletons,factor,chartWeights,
    sourceSlot,faceWeights,div_mul_cancel₀ _ p.g.a.property.ne',
    div_mul_cancel₀ _ p.e.a.property.ne',div_mul_cancel₀ _ p.e.b.property.ne']
  rw [show p.overE.a.val / p.g.a.val = p.overE.b.val / p.g.b.val from ex,
    div_mul_cancel₀ _ p.g.b.property.ne']
  all_goals rfl

theorem face_weights_pos (p : PieceR) (ex : ratio p.g p.overE) (k i) :
    0 < faceWeights p k i := by
  rw [← compatibility p ex k i]
  exact mul_pos (MirrorTet.unitWeights_pos (singletons_pos p _) _) (chart_pos p _)

theorem all_prescribed {v : Tet} {p : PieceR} {I : Type} {K : Set Cubical.X}
    {L : HexFilling K I} (h : ∀ k, WeightedTriangle.Carried L (target v k) (faceWeights p k)) :
    Prescribes L v p := by
  constructor
  · intro k
    fin_cases k
    · exact h 0
    · exact h 1
  · intro k
    fin_cases k
    · exact h 2
    · exact h 3

#print axioms PairRat
#print axioms PieceRat
#print axioms chart_pos
#print axioms singletons_pos
#print axioms PieceRat.chart
#print axioms PieceRat.ratios
#print axioms target_eq
#print axioms target_independent
#print axioms compatibility
#print axioms face_weights_pos
#print axioms all_prescribed
end
end PolyHex.LocalSplit
