import SingularEdge
import Boundary
import Mathlib.Data.Fin.VecNotation

/-!
The standard closed simplex and finite singular two-chains in three-space.
A chain is a list, and all sums are taken mod two. Test functions can
distinguish any two parameterized paths except for reversal and equality
on the unit interval. In particular they need not be cocycles. We use
these tests only to specify equality of unsigned boundary chains.
-/
namespace PolyHex.Singular
open PolyHex.Parity
noncomputable section

def A : X := ![1,0,0]
def B : X := ![0,1,0]
def C : X := ![0,0,1]

def Δ : Set X := {p | (∀ i, 0 ≤ p i) ∧ p 0 + p 1 + p 2 = 1}

structure Simplex (K : Set X) where
  map : X → X
  cont : ContinuousOn map Δ
  into : Set.MapsTo map Δ K

structure Test (w : Path → Bool) : Prop where
  congr : ∀ {a b : Path}, Set.EqOn a b (Set.Icc 0 1) → w a = w b
  reverse : ∀ a, w (rev a) = w a

variable {K : Set X} {q : ℕ}
def rim (w : Path → Bool) (s : Simplex K) :=
  addBit (addBit (w (side s.map A B)) (w (side s.map B C))) (w (side s.map C A))

def Bounds (K : Set X) (edges : Fin q → X × X) (v : Fin q → Bool) : Prop :=
  ∃ chain : List (Simplex K), ∀ w : Path → Bool, Test w →
    total chain (rim w) = dot v (fun j => w (line (edges j).1 (edges j).2))

def EvenBoundaries (K : Set X) (edges : Fin q → X × X) : Prop :=
  ∀ v, Bounds K edges v → Boundary.parity v = false

end
end PolyHex.Singular
