import MappedSkin
import LocalRest
import ResidualInterfaces
import PatchContact

/-!
# Gluing the tetrahedral covers across a selected triangle

Every point common to two covers needs a face containing it on both
sides. For a selected triangle the seven triangles around its opening
supply these faces. Matching the two traces uses only their ranges and
the distinguished opening, so their triangle orders may differ.
-/
namespace PolyHex
open Set Cubical Prescribed

namespace TetCover
variable {P Q : Set X} {n m : ℕ} (C : TetCover n P) (D : TetCover m Q)

/-- The common face may depend on the point and may have any dimension. -/
theorem meet_of_shared (shared : ∀ x ∈ P ∩ Q, ∃ W : Set X, x ∈ W ∧
    (∃ a, IsExtreme ℝ (Tet (C.v a)) W) ∧ (∃ b, IsExtreme ℝ (Tet (D.v b)) W))
    (i : Fin n) (j : Fin m) :
    IsExtreme ℝ (Tet (C.v i)) (Tet (C.v i) ∩ Tet (D.v j)) := by
  refine (patch_exchange (T := fun a => Tet (C.v a)) (C := Tet (D.v j)) i C.meet ?_).1
  intro x hx
  obtain ⟨W,hw,⟨a,ha⟩,⟨b,hb⟩⟩ := shared x ⟨C.subset i hx.1,D.subset j hx.2⟩
  obtain ⟨left,right⟩ := patch_restrict hb (D.meet b j) (D.meet j b)
  exact ⟨a,W ∩ Tet (D.v j),⟨hw,hx.2⟩,ha.trans left,right⟩

theorem meet_of_facets {ι : Type*} {W : ι → Set X} (cover : P ∩ Q = ⋃ k, W k)
    (left : ∀ k, ∃ a, Facet (Tet (C.v a)) (W k))
    (right : ∀ k, ∃ b, Facet (Tet (D.v b)) (W k)) (i : Fin n) (j : Fin m) :
    IsExtreme ℝ (Tet (C.v i)) (Tet (C.v i) ∩ Tet (D.v j)) := by
  apply C.meet_of_shared D _ i j
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (cover.subset hx)
  obtain ⟨a,ha⟩ := left k
  obtain ⟨b,hb⟩ := right k
  exact ⟨W k,hk,⟨a,ha.1.2.2.2⟩,⟨b,hb.1.2.2.2⟩⟩

#print axioms meet_of_shared
#print axioms meet_of_facets
end TetCover

namespace Prescribed.Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

def Traced {u : p.Part R.split} (O : M.Openings A) {n : ℕ} (B : O.Batch u)
    (C : TetCover n B.rest) : Prop :=
  ∀ {v D}, O.Trace u v D → ∀ k : Fin 7, ∃ i, Facet (Tet (C.v i)) (D (some k))

variable {O : M.Openings A} {b : Fin F → Bool}

theorem Channels.traced_meet (N : O.Channels b) {n : p.Part R.split → ℕ}
    (C : ∀ u, TetCover (n u) (N.batch u).rest) (tr : ∀ u, O.Traced (N.batch u) (C u))
    {u v} (step : R.Step u v) (i : Fin (n u)) (j : Fin (n v)) :
    IsExtreme ℝ (Tet ((C u).v i)) (Tet ((C u).v i) ∩ Tet ((C v).v j)) := by
  obtain ⟨D,E,left,right,cap,same⟩ := O.trace_both step
  refine (C u).meet_of_facets (C v) (N.rest_trace left) (tr u left) ?_ i j
  intro k
  obtain ⟨(_|l),hl⟩ := same.subset (show D (some k) ∈ range D from mem_range_self _)
  · have bad := (O.trace_partition left).2.1 (cap.trans hl)
    cases bad
  · rw [← hl]
    exact tr v right l

#print axioms Traced
#print axioms Channels.traced_meet

end Prescribed.Peaks.Retained.RouteMarks.Openings
end PolyHex
