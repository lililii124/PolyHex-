import OpeningTraces
import SolidHex

/-!
# Partial meshes of closed passage cells

A batch contains only the unrefined frusta. It may leave a large
unfilled complement. Every closed contact with the parent boundary
is either on the preserved base or on a full selected opening.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

def Contact (u : p.Part R.split) (c : SolidHex) : Prop :=
  (∃ f, R.owner (R.leaf f) = u ∧
    c.cell.body ∩ frontier (p.piece R.split u) = (Q.quad f).body ∧
    Facet c.cell.body (Q.quad f).body) ∨
  ∀ x ∈ c.cell.body ∩ frontier (p.piece R.split u),
    ∃ v C, O.Trace u v C ∧ x ∈ C none ∧ Facet c.cell.body (C none)

structure Batch (u : p.Part R.split) where
  size : ℕ
  hex : Fin size → SolidHex
  small : size ≤ 4
  inside : ∀ i, (hex i).cell.body ⊆ p.piece R.split u
  distinct : Function.Injective (fun i => (hex i).cell.body)
  meet : ∀ i j, IsExtreme ℝ (hex i).cell.body ((hex i).cell.body ∩ (hex j).cell.body)
  contact : ∀ i, O.Contact u (hex i)
  base : ∀ f, R.owner (R.leaf f) = u → ∃ i, Facet (hex i).cell.body (Q.quad f).body
  portal : ∀ v, R.Step u v → ∃ i C, O.Trace u v C ∧ Facet (hex i).cell.body (C none)
  used : ∀ _i : Fin size, ∃ d, R.owner d = u

#print axioms Contact
#print axioms Batch

end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
