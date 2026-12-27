import TilePairs
import TileSeal
import TetSeal

/-!
# Tetrahedral meshes from block certificates

Pair separation and full rank are inherited by any sublist of blocks.
Covering a convex parent additionally needs containment and a boundary
or neighbor witness for each face in the chosen subfamily.
-/
namespace PolyHex.TileCert
open Set Prescribed

abbrev Elem (l : List Block) := {a : Block // a ∈ l}

instance elemFinite (l : List Block) : Finite (Elem l) :=
  l.finite_toSet.to_subtype

noncomputable def support (l : List Block) (k : ℤ) :=
  ⋃ i : Elem l, Tet (i.val.real k)

def Good (l : List Block) := ∀ a ∈ l, a.good = true

structure Mesh (l : List Block) (k : ℤ) : Prop where
  rank : ∀ i : Elem l, AffineIndependent ℝ (i.val.real k)
  meet : ∀ i j : Elem l, IsExtreme ℝ (Tet (i.val.real k))
    (Tet (i.val.real k) ∩ Tet (j.val.real k))
  unique : Function.Injective (fun i : Elem l => Tet (i.val.real k))

variable {l ts : List Block} {k : ℤ}

theorem mesh (hk : 0 < k) (pairs : Pairs l) (good : Good l) : Mesh l k := by
  have sep (i j : Elem l) (ne : i ≠ j) : Separated i.val j.val :=
    pairs.split i.property j.property (fun e => ne (Subtype.ext e))
  refine ⟨fun i => i.val.rank hk (good _ i.property), ?_, ?_⟩
  · intro i j
    by_cases e : i = j
    · subst j
      rw [inter_self]
    · exact ((sep i j e).sound hk).1
  · intro i j eq
    by_contra ne
    exact ((sep i j ne).sound hk).2 eq

theorem Mesh.restrict (h : Mesh l k) (sub : ∀ a ∈ ts, a ∈ l) : Mesh ts k := by
  let incl : Elem ts → Elem l := fun i => ⟨i.val, sub _ i.property⟩
  refine ⟨fun i => h.rank (incl i), fun i j => h.meet (incl i) (incl j), ?_⟩
  intro i j eq
  have same : incl i = incl j := h.unique eq
  exact Subtype.ext (congrArg (fun a : Elem l => a.val) same)

theorem Mesh.cover (h : Mesh l k) {pts : List Turns.Point} (ne : l ≠ [])
    (inside : ∀ a ∈ l, Tet (a.real k) ⊆ hull pts k)
    (hs : ∀ a ∈ l, ∀ i, opposite (a.real k) i ⊆ frontier (hull pts k) ∨
      ∃ d ∈ l, d ≠ a ∧ opposite (a.real k) i ⊆ Tet (d.real k)) :
    support l k = hull pts k := by
  have : Nonempty (Elem l) := by
    cases l with
    | nil => exact (ne rfl).elim
    | cons a bs => exact ⟨⟨a, List.mem_cons_self a bs⟩⟩
  refine sealed_cover (fun i : Elem l => i.val.real k) (convex_convexHull ℝ _)
    (fun i => inside _ i.property) h.rank h.meet h.unique ?_
  intro i j
  rcases hs _ i.property j with edge | ⟨b, mb, diff, face⟩
  · exact Or.inl edge
  · exact Or.inr ⟨⟨b, mb⟩, fun eq => diff (congrArg Subtype.val eq), face⟩

#print axioms mesh
#print axioms Mesh.restrict
#print axioms Mesh.cover
end PolyHex.TileCert
