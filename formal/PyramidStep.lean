import DiagonalEdge

/-!
# Data retained by one diagonal replacement

Tetrahedra missing the midpoint are kept. The rest are replaced by cones
over the two prescribed halves and over the old opposite triangles that
miss the midpoint.
-/
namespace PolyHex.Prescribed
open Cubical Set
variable {K : Set X} {F q T U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

def peak (z : X) (E : Set X) : Set X := convexHull ℝ (insert z E)

def Compatible.Has (t : Compatible Q diag T) (E : Set X) : Prop := ∃ i, Tet (t.vertices i) = E

structure PyramidStep (t : Compatible Q diag T) (f : Fin F) (z : X)
    (r : Compatible Q diag U) : Prop where
  inside : z ∈ interior K
  rational : RationalPoint z
  inherits : Q.Rational → t.Rational → r.Rational
  fresh : ∀ i, Q.diagPoint diag f ∉ Tet (t.vertices i) → z ∉ Tet (t.vertices i)
  keep : ∀ i, Q.diagPoint diag f ∉ Tet (t.vertices i) → r.Has (Tet (t.vertices i))
  base : ∀ b, r.Has (peak z (Q.triangle diag (f,b)))
  generated : ∀ j, (∃ b, Tet (r.vertices j) = peak z (Q.triangle diag (f,b))) ∨
    ∃ i, (Q.diagPoint diag f ∉ Tet (t.vertices i) ∧ Tet (r.vertices j) = Tet (t.vertices i)) ∨
      (Q.diagPoint diag f ∈ Tet (t.vertices i) ∧ ∃ a, Q.diagPoint diag f ∉ opposite (t.vertices i) a ∧
        Tet (r.vertices j) = peak z (opposite (t.vertices i) a))

def PyramidSteps : Prop :=
  ∀ {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag}, Domain K →
    ∀ (t : Compatible Q diag T) (f : Fin F), ∃ U z, ∃ r : Compatible Q diag U, PyramidStep t f z r

structure Peaks (t : Compatible Q diag T) (A : Set (Fin F)) (z : Fin F → X) : Prop where
  inside : ∀ f ∈ A, z f ∈ interior K
  rational : ∀ f ∈ A, RationalPoint (z f)
  distinct : Set.InjOn z A
  base : ∀ f ∈ A, ∀ b, t.Has (peak (z f) (Q.triangle diag (f,b)))

#print axioms peak
#print axioms PyramidSteps
#print axioms Peaks
end PolyHex.Prescribed
