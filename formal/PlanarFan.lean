import ConeGrid

/-!
# A planar triangulation problem

All input sets lie in one triangle. The base pieces B may include
vertices and empty sets. The cones can also be lower dimensional.
The output does not need any information from a three-dimensional solid.
-/
namespace PolyHex.Prescribed
open Set Cubical

structure PlanarFan (I : Type) where
  frame : Fin 3 → X
  independent : AffineIndependent ℝ frame
  v : X
  member : v ∈ Tri frame
  not_corner : v ∉ range frame
  R : Set X
  finite : R.Finite
  missing : v ∉ R
  B : I → Set X
  S : Set X
  planar : S ⊆ Tri frame
  around : ∃ U : Set X, IsOpen U ∧ v ∈ U ∧ U ∩ Tri frame ⊆ S
  cover : ∀ x, x ∈ S ↔ ∃ i, x ∈ convexHull ℝ (insert v (B i))
  bases : ∀ i, B i = convexHull ℝ (R ∩ B i)
  last : ∀ i, ∀ x ∈ B i, ∀ y ∈ S, x ∉ openSegment ℝ v y
  contact : ∀ i j, IsExtreme ℝ (B i) (B i ∩ B j)
  radial : ∀ i j, IsExtreme ℝ (convexHull ℝ (insert v (B i)))
    (convexHull ℝ (insert v (B i)) ∩ convexHull ℝ (insert v (B j)))

namespace PlanarFan
variable {I : Type} (P : PlanarFan I)

structure Solution where
  count : ℕ
  vertices : Fin count → Fin 3 → X
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  cover : ∀ x, x ∈ P.S ↔ ∃ i, x ∈ Tri (vertices i)
  old : ∀ i, range (vertices i) ⊆ P.R
  contact : ∀ i k, IsExtreme ℝ (Tri (vertices i)) (Tri (vertices i) ∩ Tri (vertices k))
  rim : ∀ k, (P.B k).Nonempty → ∃ i, IsExtreme ℝ (Tri (vertices i)) (P.B k)

theorem base_sub (i) : P.B i ⊆ P.S :=
  fun x hx => (P.cover x).mpr ⟨i,subset_convexHull ℝ _ (mem_insert_of_mem _ hx)⟩

theorem self : P.v ∈ P.S := by
  obtain ⟨_,_,h,s⟩ := P.around
  exact s ⟨h,P.member⟩

theorem away (i) : P.v ∉ P.B i :=
  fun hv => P.last i _ hv _ P.self (by simp)

theorem compact (i) : IsCompact (P.B i) := by
  rw [P.bases i]
  exact (P.finite.inter_of_left _).isCompact_convexHull

theorem convex (i) : Convex ℝ (P.B i) := by
  rw [P.bases i]
  exact convex_convexHull ℝ _

theorem star (x) (hx : x ∈ P.S) : segment ℝ P.v x ⊆ P.S := by
  obtain ⟨i,hi⟩ := (P.cover x).mp hx
  exact fun y hy => (P.cover y).mpr ⟨i,(convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (mem_insert _ _)) hi hy⟩

end PlanarFan

def PlanarRemoval : Prop := ∀ {I : Type} [Finite I] (P : PlanarFan I), Nonempty P.Solution

#print axioms PlanarFan.base_sub
#print axioms PlanarFan.self
#print axioms PlanarFan.away
#print axioms PlanarFan.compact
#print axioms PlanarFan.convex
#print axioms PlanarFan.star
#print axioms PlanarRemoval

end PolyHex.Prescribed
