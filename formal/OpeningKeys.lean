import OpeningTraces
import CapInterior

/-!
# One geometric opening per selected interface

A reversal crosses between different original regions. An internal
split crosses between two children of a single region. These two
origins cannot coincide, and the ordered pair of children fixes the
incidence in either case.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)
  {u v : p.Part R.split} {W V E : Set X}

def Window (u v : p.Part R.split) (W : Set X) : Prop :=
  ∃ C, O.Trace u v C ∧ C none = W

theorem trace_unique {C D} (a : O.Trace u v C) (b : O.Trace u v D) : C = D := by
  rcases a with ⟨d,rfl,rfl,rfl⟩|⟨i,a,h,rfl,rfl,rfl⟩ <;>
    rcases b with ⟨e,left,right,rfl⟩|⟨j,b,k,left,right,rfl⟩
  · have eq := R.dart_ext e d (R.same_source left) (R.same_source right)
    rw [eq]
  · exact (R.ne d.2.property ((R.same_source left).symm.trans (R.same_source right))).elim
  · exact (R.ne e.2.property ((R.same_source left).trans (R.same_source right).symm)).elim
  · have eq : j = i := Sum.inr.inj (R.same_source left)
    subst j
    have same : b = a := R.split_unique h left
    subst b
    rfl

theorem window_outside (d : R.Dart) :
    O.Window (R.owner d) (R.owner (R.track.rev d)) (O.outside d).cap :=
  ⟨_,Or.inl ⟨d,rfl,rfl,rfl⟩,rfl⟩

theorem window_inside (i : p.Leftover) (h : R.split i) (a : R.Next (.inr i)) :
    O.Window (R.owner (R.port i a)) (R.owner (R.port i (R.mate i a))) (O.inside i h a).cap :=
  ⟨_,Or.inr ⟨i,a,h,rfl,rfl,rfl⟩,rfl⟩

theorem window_unique (a : O.Window u v W) (b : O.Window u v V) : W = V := by
  obtain ⟨C,hC,rfl⟩ := a
  obtain ⟨D,hD,rfl⟩ := b
  rw [O.trace_unique hC hD]

theorem window_step (a : O.Window u v W) : R.Step u v := by
  obtain ⟨C,h,_⟩ := a
  rcases h with ⟨d,rfl,rfl,_⟩|⟨i,b,cut,rfl,rfl,_⟩
  · exact R.step_rev d
  · exact Or.inr ⟨i,b,cut,rfl,rfl⟩

theorem window_exists (h : R.Step u v) : ∃ W, O.Window u v W := by
  obtain ⟨C,_,t,_⟩ := O.trace_both h
  exact ⟨_,C,t,rfl⟩

theorem window_symm (a : O.Window u v W) : O.Window v u W := by
  obtain ⟨C,D,t,r,eq,_⟩ := O.trace_both (O.window_step a)
  exact ⟨D,r,eq.symm.trans (O.window_unique ⟨C,t,rfl⟩ a)⟩

theorem window_sub (a : O.Window u v W) :
    W ⊆ p.piece R.split u ∩ p.piece R.split v := by
  obtain ⟨C,t,rfl⟩ := a
  rw [← (O.trace_partition t).1]
  exact subset_iUnion C none

theorem window_triangle (a : O.Window u v W) :
    ∃ t : Fin 3 → X, AffineIndependent ℝ t ∧
      Tri t = p.piece R.split u ∩ p.piece R.split v := by
  obtain ⟨C,t,_⟩ := a
  rcases t with ⟨d,rfl,rfl,_⟩|⟨i,b,h,rfl,rfl,_⟩
  · exact ⟨_,(O.outside d).ind,(O.outside d).hull.trans (R.crossing d).symm⟩
  · exact ⟨_,(O.inside i h b).ind,(O.inside i h b).hull⟩

theorem window_nonempty (a : O.Window u v W) : W.Nonempty := by
  have nonempty {S : Set X} {x : X} {w : X → ℝ} (D : OpeningChart S x w) :
      D.cap.Nonempty := by
    rw [D.cap_hull]
    exact (range_nonempty D.corner).mono (subset_convexHull ℝ _)
  obtain ⟨C,t,rfl⟩ := a
  rcases t with ⟨d,rfl,rfl,rfl⟩|⟨i,b,h,rfl,rfl,rfl⟩
  · exact nonempty (O.outside d)
  · exact nonempty (O.inside i h b)

/-- A contact on any part of the closed opening forces the entire
    selected triangle to lie in the extreme subset of the first cell. -/
theorem window_forces (a : O.Window u v W) (ex : IsExtreme ℝ (p.piece R.split u) E)
    (hit : (W ∩ E).Nonempty) : p.piece R.split u ∩ p.piece R.split v ⊆ E := by
  obtain ⟨C,t,rfl⟩ := a
  rcases t with ⟨d,rfl,rfl,rfl⟩|⟨i,b,h,rfl,rfl,rfl⟩
  · rw [R.crossing]
    exact (O.outside d).cap_forces_parent (R.owner_facet d) ex hit
  · exact (O.inside i h b).cap_forces_parent (R.inner_facets i h b).1 ex hit

#print axioms Window
#print axioms trace_unique
#print axioms window_outside
#print axioms window_inside
#print axioms window_unique
#print axioms window_step
#print axioms window_exists
#print axioms window_symm
#print axioms window_sub
#print axioms window_triangle
#print axioms window_nonempty
#print axioms window_forces

end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
