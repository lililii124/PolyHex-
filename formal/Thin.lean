import FanHeight

/-!
# Subsets covered by finitely many collinear pieces
-/
namespace PolyHex.Prescribed
open Cubical Set

def Thin (E : Set X) : Prop :=
  ∃ L : Set (Set X), L.Finite ∧ (∀ S ∈ L, Collinear ℝ S) ∧ E ⊆ ⋃₀ L

theorem Thin.mono {E F : Set X} (h : Thin E) (sub : F ⊆ E) : Thin F := by
  obtain ⟨L,fin,col,inc⟩ := h
  exact ⟨L,fin,col,sub.trans inc⟩

theorem Thin.of_collinear {E : Set X} (c : Collinear ℝ E) : Thin E :=
  ⟨{E},finite_singleton E,fun _ h => (show _ = E from h).symm ▸ c,
    fun _ h => mem_sUnion.mpr ⟨E,mem_singleton E,h⟩⟩

theorem Thin.union {E F : Set X} (a : Thin E) (b : Thin F) : Thin (E ∪ F) := by
  obtain ⟨L,fin,col,inc⟩ := a
  obtain ⟨M,mfin,mcol,minc⟩ := b
  exact ⟨L ∪ M,fin.union mfin,fun s h => h.elim (col s) (mcol s),by
    rw [sUnion_union]; exact union_subset_union inc minc⟩

theorem Thin.singleton {a : X} : Thin {a} := Thin.of_collinear (collinear_singleton ℝ a)

#print axioms Thin.singleton
#print axioms Thin
#print axioms Thin.mono
#print axioms Thin.of_collinear
#print axioms Thin.union

end PolyHex.Prescribed
