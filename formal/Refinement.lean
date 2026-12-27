import CutGrid
import TriBudget

/-!
# A tetrahedralization refining the prescribed boundary
-/

namespace PolyHex.Prescribed
open Set Cubical

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

/-- Each boundary triangle has a trace which is a face, possibly empty,
    of each tetrahedron. It may be subdivided over several tetrahedra. -/
structure Refined (Q : Grid K F q) (diag : Fin F → Bool) (T : ℕ) where
  vertices : Fin T → Fin 4 → X
  independent : ∀ i, AffineIndependent ℝ (vertices i)
  nodup : Function.Injective (fun i => Tet (vertices i))
  cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ Tet (vertices i)
  contact : ∀ i j, IsExtreme ℝ (Tet (vertices i)) (Tet (vertices i) ∩ Tet (vertices j))
  trace : ∀ i j, IsExtreme ℝ (Tet (vertices i)) (Tet (vertices i) ∩ Q.triangle diag j)

namespace Refined
variable (t : Refined Q diag T)

def Rational := ∀ i j, RationalPoint (t.vertices i j)

def Extra : Set X := {x | ∃ i a, t.vertices i a = x ∧ x ∈ frontier K ∧
    ∀ f k, (Q.quad f).v k ≠ x}

def Clean := ∀ i a (j : Fin F × Bool), t.vertices i a ∈ Q.triangle diag j →
  t.vertices i a ∈ range (halfTriple (Q.quad j.1) (diag j.1) j.2)

theorem finite_extra : t.Extra.Finite := by
  refine (finite_range (fun p : Fin T × Fin 4 => t.vertices p.1 p.2)).subset ?_
  rintro x ⟨i,a,h,_⟩
  exact ⟨(i,a),h⟩

theorem traces_cover (hc : IsClosed K) (j : Fin F × Bool) :
    Q.triangle diag j = ⋃ i, Tet (t.vertices i) ∩ Q.triangle diag j := by
  ext x
  rw [mem_iUnion]
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := (t.cover x).mp (hc.frontier_subset ((Q.triangle_skin diag x).mpr ⟨j,hx⟩))
    exact ⟨i,hi,hx⟩
  · rintro ⟨_,_,hx⟩
    exact hx

end Refined

#print axioms Refined.finite_extra
#print axioms Refined.traces_cover

end PolyHex.Prescribed
