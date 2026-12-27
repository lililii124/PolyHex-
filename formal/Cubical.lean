import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Parity

/-!
A finite complex of actual convex polytopes in three-space. The corner
coordinates need not form a parallelepiped. The local conditions below
are consequences of a cubical face lattice. No global coloring, comparison
between colorings, or condition on remote cycles is assumed.
-/

open Set
namespace PolyHex.Cubical
open PolyHex.Parity
local infixl:65 " ⊕₂ " => addBit

abbrev X := Fin 3 → ℝ
abbrev Corner := Bool × Bool × Bool

/-- The two intermediate corners on a three-coordinate walk. -/
def first (u v : Corner) : Corner := (v.1, u.2.1, u.2.2)
def second (u v : Corner) : Corner := (v.1, v.2.1, u.2.2)
def bit (u : Corner) : Bool := u.1 ⊕₂ u.2.1 ⊕₂ u.2.2

def Adj (u v : Corner) : Prop :=
  (u.1 ≠ v.1 ∧ u.2 = v.2) ∨
  (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
  (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)

instance (u v : Corner) : Decidable (Adj u v) := by unfold Adj; infer_instance

theorem bit_edge : ∀ u v, Adj u v → bit u ⊕₂ bit v = true := by decide

private theorem walk : ∀ u v : Corner,
    (u = first u v ∨ Adj u (first u v)) ∧
    (first u v = second u v ∨ Adj (first u v) (second u v)) ∧
    (second u v = v ∨ Adj (second u v) v) := by decide

structure HexCell where
  corner : Corner → X
  injective : Function.Injective corner
  body : Set X
  hull : body = convexHull ℝ (range corner)
  closed : IsClosed body
  extreme : ∀ u, corner u ∈ body.extremePoints ℝ
  edges : ∀ u v, Adj u v ↔ u ≠ v ∧ IsExtreme ℝ body (segment ℝ (corner u) (corner v))
  face_walk : ∀ S : Set X, Convex ℝ S → IsExtreme ℝ body S →
    ∀ u v, corner u ∈ S → corner v ∈ S →
      corner (first u v) ∈ S ∧ corner (second u v) ∈ S

namespace HexCell
variable (c : HexCell)

theorem convex : Convex ℝ c.body := c.hull.symm ▸ convex_convexHull ℝ (range c.corner)

theorem inside (u) : c.corner u ∈ c.body := (c.extreme u).1

theorem vertices : c.body.extremePoints ℝ = range c.corner := by
  apply Subset.antisymm
  · rw [c.hull]
    exact extremePoints_convexHull_subset
  · rintro _ ⟨u, rfl⟩
    exact c.extreme u

/-- A nonempty extreme subset of a finite convex hull contains a generator. -/
theorem corner_in {F : Set X} (h : IsExtreme ℝ c.body F) (hne : F.Nonempty) :
    ∃ u, c.corner u ∈ F := by
  by_contra hn
  have hs : range c.corner ⊆ c.body \ F := by
    rintro _ ⟨u,rfl⟩
    exact ⟨c.inside u,fun hu => hn ⟨u,hu⟩⟩
  have hi := convexHull_min hs (h.convex_diff c.convex)
  rw [← c.hull] at hi
  obtain ⟨x,hx⟩ := hne
  exact (hi (h.1 hx)).2 hx

noncomputable def color (x : X) : Bool := bit (Function.invFun c.corner x)

theorem color_at (u) : c.color (c.corner u) = bit u := by
  unfold color
  rw [Function.leftInverse_invFun c.injective u]

end HexCell

structure Mesh (K : Set X) (ι : Type) where
  cell : ι → HexCell
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ (cell i).body
  meet : ∀ i j, IsExtreme ℝ (cell i).body ((cell i).body ∩ (cell j).body)

namespace Mesh
variable {ι : Type} {K : Set X} (m : Mesh K ι)

theorem subset (i : ι) : (m.cell i).body ⊆ K := fun x h => (m.cover x).mpr ⟨i,h⟩

/-- Any face contained in another cell is also a face of that cell. -/
theorem transfer {i j : ι} {F : Set X}
    (hi : IsExtreme ℝ (m.cell i).body F) (hj : F ⊆ (m.cell j).body) :
    IsExtreme ℝ (m.cell j).body F :=
  (m.meet j i).trans (hi.mono inter_subset_right (subset_inter hj hi.1))

theorem vertex_transfer {i j : ι} {x : X} (hi : x ∈ range (m.cell i).corner)
    (hj : x ∈ (m.cell j).body) : x ∈ range (m.cell j).corner := by
  rw [← (m.cell i).vertices] at hi
  rw [← (m.cell j).vertices]
  exact isExtreme_singleton.mp (m.transfer (isExtreme_singleton.mpr hi)
    (singleton_subset_iff.mpr hj))

private theorem step {i j : ι} {u v : Corner}
    (hu : (m.cell i).corner u ∈ (m.cell j).body)
    (hv : (m.cell i).corner v ∈ (m.cell j).body)
    (h : u = v ∨ Adj u v) :
    (m.cell j).color ((m.cell i).corner u) ⊕₂ (m.cell j).color ((m.cell i).corner v)
      = bit u ⊕₂ bit v := by
  rcases h with rfl|h
  · exact (by decide : ∀ a b : Bool, a ⊕₂ a = b ⊕₂ b) _ _
  obtain ⟨p,hp⟩ := m.vertex_transfer (i:=i) (mem_range_self u) hu
  obtain ⟨q,hq⟩ := m.vertex_transfer (i:=i) (mem_range_self v) hv
  have ⟨hne,he⟩ := ((m.cell i).edges u v).mp h
  have e := m.transfer (i:=i) (j:=j) he ((m.cell j).convex.segment_subset hu hv)
  have ne : p ≠ q := by
    rintro rfl
    exact hne ((m.cell i).injective (hp.symm.trans hq))
  rw [← hp,← hq] at e ⊢
  rw [(m.cell j).color_at,(m.cell j).color_at,bit_edge _ _ h]
  exact bit_edge _ _ (((m.cell j).edges p q).mpr ⟨ne,e⟩)

private theorem chain3 : ∀ a b c d x y z w : Bool,
    a ⊕₂ b = x ⊕₂ y → b ⊕₂ c = y ⊕₂ z → c ⊕₂ d = z ⊕₂ w →
    a ⊕₂ d = x ⊕₂ w := by decide

/-- Pairwise color differences agree even when the individual labels do not. -/
theorem overlap {i j : ι} {x y : X} (hx : x ∈ range (m.cell i).corner)
    (hy : y ∈ range (m.cell i).corner)
    (hxj : x ∈ (m.cell j).body) (hyj : y ∈ (m.cell j).body) :
    (m.cell j).color x ⊕₂ (m.cell j).color y =
      (m.cell i).color x ⊕₂ (m.cell i).color y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨v,rfl⟩ := hy
  obtain ⟨fa,fb⟩ := (m.cell i).face_walk _ ((m.cell i).convex.inter (m.cell j).convex)
    (m.meet i j) u v ⟨(m.cell i).inside u,hxj⟩ ⟨(m.cell i).inside v,hyj⟩
  obtain ⟨a,b,c⟩ := walk u v
  rw [(m.cell i).color_at,(m.cell i).color_at]
  exact chain3 _ _ _ _ _ _ _ _ (m.step hxj fa.2 a) (m.step fa.2 fb.2 b) (m.step fb.2 hyj c)

end Mesh
#print axioms bit_edge
#print axioms HexCell.convex
#print axioms HexCell.vertices
#print axioms HexCell.corner_in
#print axioms HexCell.color_at
#print axioms Mesh.transfer
#print axioms Mesh.vertex_transfer
#print axioms Mesh.overlap

end PolyHex.Cubical
