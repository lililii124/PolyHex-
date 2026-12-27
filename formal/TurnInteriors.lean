import SharedCap
import TurnAssembly

/-!
# The three internal caps of each pyramid turn

Both neighboring bands contain each internal slice. Its relative
interior is therefore separated from the closed remainder of the
parent pyramid.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {f : Fin F}
  (T : M.TurnChart A f)

theorem slice_pair (b : Bool) (k : Fin 5) (lo : k ≠ 0) (hi : k ≠ 4) :
    ∃ (i j : Fin 4) (g : Quad), i ≠ j ∧ g.body = T.slice b k ∧
      g.body ⊆ ((T.mesh b).cell i).body ∧ g.body ⊆ ((T.mesh b).cell j).body := by
  have index : ∀ k : Fin 5, k ≠ 0 → k ≠ 4 →
      ∃ i j : Fin 4, i.succ = k ∧ j.castSucc = k ∧ i ≠ j := by decide
  obtain ⟨i,j,left,right,ne⟩ := index k lo hi
  have eq : ((T.hex b i).face 5).body = T.slice b k := by rw [T.top,left]
  have other : ((T.hex b j).face 4).body = T.slice b k := by rw [T.bottom,right]
  exact ⟨i,j,_,ne,eq,(T.hex b i).face_sub 5,
    (eq.trans other.symm).subset.trans ((T.hex b j).face_sub 4)⟩

theorem slice_interior (b : Bool) (k : Fin 5) (lo : k ≠ 0) (hi : k ≠ 4) :
    Assembly.relativeInterior (T.slice b k) ⊆ interior (T.region b) := by
  obtain ⟨i,j,g,ne,eq,left,right⟩ := T.slice_pair b k lo hi
  rw [← eq]
  exact FacetGeometry.shared_relative (T.regular b) left right ne

theorem slice_disjoint (b : Bool) (k : Fin 5) (lo : k ≠ 0) (hi : k ≠ 4) :
    Disjoint (Assembly.relativeInterior (T.slice b k))
      (closure (p.piece R.split (R.owner (R.leaf f)) \ T.region b)) := by
  obtain ⟨i,j,g,ne,eq,left,right⟩ := T.slice_pair b k lo hi
  rw [← eq]
  exact FacetGeometry.shared_disjoint (T.regular b) left right ne _

#print axioms slice_pair
#print axioms slice_interior
#print axioms slice_disjoint

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.TurnChart
