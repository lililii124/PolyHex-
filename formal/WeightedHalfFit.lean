import WeightedHalfFitCases

/-!
# A filling for every labelled tetrahedron with physical weight data

No compatibility equation is required of the four input triangles.
The vertex permutation used in the proof is a change of local names
and leaves the tetrahedron and its assigned data unchanged.
-/
namespace PolyHex.TileRule
open Set Cubical LocalSplit
open Prescribed (HexFilling RationalPoint)

variable {v : Tet} {d b : Bool} (hv : AffineIndependent ℝ v) (w : Weight)

include hv in
theorem mixed22 (different : d ≠ b) :
    ∃ L : HexFilling (hull v) (Fin 688), Fits w L v ![d,d,b,b] ∧
      ((∀ i, RationalPoint (v i)) → Rat w → L.Rational) := by
  obtain ⟨L,h,rat⟩ := fill22 hv (data22 w v)
  exact ⟨L,fits22 different h,fun rv rw => rat rv (rw.data22_rat v)⟩

include hv in
theorem mixed31 (different : d ≠ b) :
    ∃ L : HexFilling (hull v) (Fin 258), Fits w L v ![d,d,d,b] ∧
      ((∀ i, RationalPoint (v i)) → Rat w → L.Rational) := by
  obtain ⟨L,h,rat⟩ := fill31_centroid hv (data31 w v)
  exact ⟨L,fits31 different h,fun rv rw => rat rv (rw.data31_rat v)⟩

include hv in
theorem uniform40 (d : Bool) :
    ∃ L : HexFilling (hull v) (Fin 774), Fits w L v ![d,d,d,d] ∧
      ((∀ i, RationalPoint (v i)) → Rat w → L.Rational) := by
  obtain ⟨L,h,rat⟩ := fill40_centroid hv (data40 w v)
  exact ⟨L,fits40 d h,fun rv rw => rat rv (rw.data40_rat v)⟩

include hv in
theorem ordered_fill (c : Fin 4 → Bool) (order : c = ![d,d,d,b] ∨ c = ![d,d,b,b]) :
    ∃ n ≤ 774, ∃ L : HexFilling (hull v) (Fin n), Fits w L v c ∧
      ((∀ i, RationalPoint (v i)) → Rat w → L.Rational) := by
  by_cases eq : d = b
  · subst b
    rw [order.elim id id]
    exact ⟨774,le_rfl,uniform40 hv w d⟩
  · rcases order with rfl|rfl
    · exact ⟨258,by decide,mixed31 hv w eq⟩
    · exact ⟨688,by decide,mixed22 hv w eq⟩

include hv in
theorem fill (c : Fin 4 → Bool) :
    ∃ n ≤ 774, ∃ L : HexFilling (hull v) (Fin n), Fits w L v c ∧
      ((∀ i, RationalPoint (v i)) → Rat w → L.Rational) := by
  obtain ⟨e,d,b,order⟩ := classify c
  have hi : AffineIndependent ℝ (v ∘ e) := hv.comp_embedding e.toEmbedding
  obtain ⟨n,bound,L,fit,rat⟩ := ordered_fill hi w (c ∘ e) order
  rw [← hull_permute v e]
  exact ⟨n,bound,L,(fits_permute e).mp fit,fun rv rw => rat (fun i => rv (e i)) rw⟩

#print axioms mixed22
#print axioms mixed31
#print axioms uniform40
#print axioms ordered_fill
#print axioms fill
end PolyHex.TileRule
