import Prescribed
import Mathlib.Data.ZMod.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

namespace PolyHex.Topp
open Set Prescribed Cubical

abbrev Bit := ZMod 2

def InStar {ι : Type} (C : ι → Set X) (a : ι → ι → Prop)
    (j : ι → ι → Bit) (x : X) (l : ι → Bit) : Prop :=
  ∀ i k, a i k → x ∈ C i → x ∈ C k → l k - l i = j i k

def StarExact {ι : Type} (C : ι → Set X) (a : ι → ι → Prop)
    (j : ι → ι → Bit) (x : X) : Prop :=
  (∃ l, InStar C a j x l) ∧
  ∀ f g, InStar C a j x f → InStar C a j x g →
    ∀ i k, x ∈ C i → x ∈ C k → f i - g i = f k - g k

def DualTarget : Prop :=
  ∀ {K : Set X} {ι : Type} [Finite ι] (C : ι → Set X) (a : ι → ι → Prop)
    (j : ι → ι → Bit) (V : Set X), Domain K → SimplyConnectedSpace (↥K) →
    (∀ i, IsClosed (C i)) → (∀ i, Convex ℝ (C i)) →
    (∀ i, (interior (C i)).Nonempty) →
    (∀ x, x ∈ K ↔ ∃ i, x ∈ C i) → V.Finite →
    (∀ i k, a i k → ((C i ∩ C k) \ V).Nonempty) →
    (∀ x ∈ K \ V, StarExact C a j x) →
    ∃ l : ι → Bit, ∀ i k, a i k → l k - l i = j i k

def PrimalTarget : Prop :=
  ∀ {K : Set X} {ι : Type} [Finite ι] (C : ι → Set X) (p : ι → X → Bit),
    SimplyConnectedSpace (↥K) → (∀ i, IsClosed (C i)) → (∀ i, Convex ℝ (C i)) →
    (∀ x, x ∈ K ↔ ∃ i, x ∈ C i) →
    (∀ i k x y, x ∈ C i ∩ C k → y ∈ C i ∩ C k → p i y - p i x = p k y - p k x) →
    ∃ f : X → Bit, ∀ i x y, x ∈ C i → y ∈ C i → f y - f x = p i y - p i x

end PolyHex.Topp
