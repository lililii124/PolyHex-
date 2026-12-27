import PassagePorts
import OpeningChart

/-!
# Ordered charts on the two faces of a tetrahedral passage

The chart of either face is a restriction of the same homogeneous
map. Both restrictions use the route weights at the actual corners.
The marked corner is first, also when it changes at the passage.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
open Set Cubical
open Frame (referenceTetra)

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {i : p.Leftover} {a : R.Next (.inr i)} {T : Set X} {y : Mark T}
  (P : M.Passage A i a y)

private theorem restriction {S : Set X} {x : X} {k : Fin 4}
    (slot : Fin 3 → Fin 4) (face : S = opposite P.vertices k)
    (marked : x = P.vertices (slot 0))
    (inj : ∀ b c, slot b = slot c → b = c)
    (full : ∀ b, (∃ j, slot j = b) ↔ b ≠ k) :
    ∃ C : OpeningChart S x (A.weight (R.track.path (R.port i a))), C.e = P.e ∧
      C.ref = ![referenceTetra (slot 0),referenceTetra (slot 1),referenceTetra (slot 2)] := by
  have indices : range slot = univ \ {k} := by
    ext b
    simp only [mem_range,mem_diff,mem_univ,mem_singleton_iff,true_and]
    exact full b
  have ind : AffineIndependent ℝ (P.vertices ∘ slot) :=
    P.independent.comp_embedding (⟨slot,fun b c => inj b c⟩ : Fin 3 ↪ Fin 4)
  have hull : Tri (P.vertices ∘ slot) = S := by
    rw [Tri,range_comp,indices,face,opposite]
  refine ⟨⟨P.e,referenceTetra ∘ slot,P.vertices ∘ slot,ind,hull,marked.symm,
    fun j => P.realizes.vertices (slot j),fun j => P.realizes.denominators (slot j),
    fun j => P.realizes.weights (slot j)⟩,rfl,?_⟩
  funext j
  fin_cases j <;> rfl

/-- Section 4 uses 012 and 013 for a fixed mark, and 201 and 301
    for a moving mark. These precise orders use the same map on both faces. -/
theorem openings :
    ∃ C : OpeningChart (R.face (R.port i a)) (M.mark (R.port i a)).val
          (A.weight (R.track.path (R.port i a))),
    ∃ D : OpeningChart T y.val (A.weight (R.track.path (R.port i a))),
      C.e = P.e ∧ D.e = P.e ∧
      ((C.ref = ![referenceTetra 0,referenceTetra 1,referenceTetra 2] ∧
        D.ref = ![referenceTetra 0,referenceTetra 1,referenceTetra 3]) ∨
       (C.ref = ![referenceTetra 2,referenceTetra 0,referenceTetra 1] ∧
        D.ref = ![referenceTetra 3,referenceTetra 0,referenceTetra 1])) := by
  rcases P.marks with ⟨left,right⟩ | ⟨left,right⟩
  · obtain ⟨C,ce,cr⟩ := P.restriction ![0,1,2] P.entry left (by decide) (by decide)
    obtain ⟨D,de,dr⟩ := P.restriction ![0,1,3] P.exit right (by decide) (by decide)
    exact ⟨C,D,ce,de,Or.inl ⟨cr,dr⟩⟩
  · obtain ⟨C,ce,cr⟩ := P.restriction ![2,0,1] P.entry left (by decide) (by decide)
    obtain ⟨D,de,dr⟩ := P.restriction ![3,0,1] P.exit right (by decide) (by decide)
    exact ⟨C,D,ce,de,Or.inr ⟨cr,dr⟩⟩

#print axioms openings

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Passage
