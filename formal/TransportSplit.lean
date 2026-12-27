import FacetTransport
import CenterSplit

/-!
# Lifting a transport through a central split

An unchanged mark stays at the same corner in the internal triangle.
A moving mark uses the inserted centre. Thus splitting a degree-four
parent does not change the endpoint permutation on either pair.
-/
namespace PolyHex.Prescribed.CenterSplit
open Set Cubical
variable {w : Fin 4 → X} {v : X} {a b : Fin 4}

/-- The common child face has exactly one possible mark compatible
    with both prescribed outer marks. -/
theorem lift_mark (hw : AffineIndependent ℝ w) (hv : v ∈ interior (Tet w)) (ne : a ≠ b)
    {x : Mark (opposite w a)} {y : Mark (opposite w b)} (h : PairedMark x y) :
    ∃! m : Mark (Tet (insertTet w v a) ∩ Tet (insertTet w v b)),
      PairedMark x m ∧ PairedMark m y := by
  let A := Tet (insertTet w v a)
  let B := Tet (insertTet w v b)
  have left := (outer hw hv a).1.2.2.2
  have right := (outer hw hv b).1.2.2.2
  have lift {z : X} (ext : z ∈ A.extremePoints ℝ) (hit : z ∈ B) :
      z ∈ (A ∩ B).extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset inter_subset_left ⟨⟨ext.1,hit⟩,ext⟩
  have lifted : ∃ m : Mark (A ∩ B), PairedMark x m ∧ PairedMark m y := by
    rcases h with eq | ⟨out,back⟩
    · have xb : x.val ∈ B := eq.symm ▸ right.1 y.property.1
      exact ⟨⟨_,lift (left.extremePoints_subset_extremePoints x.property) xb⟩,
        Or.inl rfl,Or.inl eq⟩
    · have ext : v ∈ A.extremePoints ℝ := by
        unfold A
        rw [Tet,FlagContact.simplex_vertices (independent hw hv a)]
        exact ⟨0,rfl⟩
      have inside : v ∈ B := subset_convexHull ℝ _ ⟨0,rfl⟩
      refine ⟨⟨v,lift ext inside⟩,Or.inr ⟨?_,miss hw hv a⟩,Or.inr ⟨miss hw hv b,?_⟩⟩
      · intro hit
        exact out ((trace hw hv b).subset ⟨hit.2,frontier_face hw a x.property.1⟩)
      · intro hit
        exact back ((trace hw hv a).subset ⟨hit.1,frontier_face hw b y.property.1⟩)
  obtain ⟨m,first,last⟩ := lifted
  exact ⟨m,⟨first,last⟩,fun _ h =>
    PairedMark.unique (independent hw hv a) (outer hw hv a) (inner_left hw hv ne) h.1 first⟩

#print axioms lift_mark

end PolyHex.Prescribed.CenterSplit
