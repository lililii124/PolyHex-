import RoutePhase
import WindowIsolation

/-!
# Reversal-invariant values at physical aperture corners

The quantity prescribed here is a change of the singular edge labels
at a physical point. It is the same on the two sides of each window.
-/
namespace PolyHex.Prescribed
open Set Cubical Parity Marks
local infixl:65 " ⊕₂ " => addBit
noncomputable section

namespace OpeningChart
variable {S T : Set X} {x y : X} {u v : X → ℝ} (C : OpeningChart S x u)

theorem corner_in (j : Fin 4) : C.corner j ∈ C.cap := by
  rw [C.cap_hull]
  exact subset_convexHull ℝ _ (mem_range_self j)

theorem corner_parity {j k : Fin 4} (eq : C.corner j = C.corner k) :
    oddCorner j = oddCorner k := by
  have h := C.injective_on (Aperture.corner_mem C.ref j) (Aperture.corner_mem C.ref k) eq
  have hc := StellarMap.eval_unique C.ref_independent
    ((Aperture.coeff_sum j).trans (Aperture.coeff_sum k).symm) h
  have ht := congrFun hc 0
  fin_cases j <;> fin_cases k <;> first | rfl | norm_num [Aperture.coeff] at ht

theorem match_parity (D : OpeningChart T y v) (hS : S = T) (hx : x = y)
    (hu : u = v) (j : Fin 4) :
    ∃ k, D.corner k = C.corner j ∧ oddCorner k = oddCorner j := by
  rcases C.ordered_match D hS hx (fun i => congrFun hu (C.target i)) with ⟨eq,_⟩|⟨eq,_⟩
  · exact ⟨j,(congrFun eq j).symm,rfl⟩
  · exact ⟨-j,(eq j).symm,(by decide : ∀ j : Fin 4, oddCorner (-j) = oddCorner j) j⟩

#print axioms corner_in
#print axioms corner_parity
#print axioms match_parity
end OpeningChart

namespace Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  (O : M.Openings A) {E : Marking Q} (D : M.Phases E)

def Dye (u v : p.Part R.split) (x : X) (b : Bool) : Prop :=
  (∃ d j, R.owner d = u ∧ R.owner (R.track.rev d) = v ∧
    (O.outside d).corner j = x ∧
    Marking.edge E (M.mark d).val x ⊕₂ D.out d ⊕₂ oddCorner j = b) ∨
  (∃ i a h j, R.owner (R.port i a) = u ∧ R.owner (R.port i (R.mate i a)) = v ∧
    (O.inside i h a).corner j = x ∧
    Marking.edge E (M.middle i h a).val x ⊕₂ D.inside i h a ⊕₂ oddCorner j = b)

variable {O D} {u v l m : p.Part R.split} {x : X} {b c : Bool}

theorem Dye.window (h : O.Dye D u v x b) : ∃ W, O.Window u v W ∧ x ∈ W := by
  rcases h with ⟨d,j,rfl,rfl,rfl,_⟩|⟨i,a,h,j,rfl,rfl,rfl,_⟩
  · exact ⟨_,O.window_outside d,(O.outside d).corner_in j⟩
  · exact ⟨_,O.window_inside i h a,(O.inside i h a).corner_in j⟩

theorem Dye.reverse (h : O.Dye D u v x b) : O.Dye D v u x b := by
  rcases h with ⟨d,j,rfl,rfl,rfl,rfl⟩|⟨i,a,h,j,rfl,rfl,rfl,rfl⟩
  · obtain ⟨k,hk,eq⟩ := (O.outside d).match_parity (O.outside (R.track.rev d))
      (R.face_rev d).symm (M.same d).symm (A.weight_rev d).symm j
    refine Or.inl ⟨_,k,rfl,rfl,hk,?_⟩
    rw [M.same,D.rev,eq]
  · obtain ⟨k,hk,eq⟩ := (O.inside i h a).match_parity (O.inside i h (R.mate i a))
      (R.inner_mate i a).symm (M.shared i h a).symm (A.weight_turn (R.port i a)).symm j
    refine Or.inr ⟨_,_,h,k,rfl,by rw [R.mate_mate],hk,?_⟩
    rw [M.shared,D.inside_same,eq]

theorem Dye.same (h : O.Dye D u v x b) (k : O.Dye D u v x c) : b = c := by
  rcases h with ⟨d,j,rfl,rfl,rfl,rfl⟩|⟨i,a,h,j,rfl,rfl,rfl,rfl⟩ <;>
    rcases k with ⟨e,k,left,right,eq,rfl⟩|⟨l,b,t,k,left,right,eq,rfl⟩
  · have ee := R.dart_ext e d (R.same_source left) (R.same_source right)
    subst e
    rw [(O.outside d).corner_parity eq]
  · exact (R.ne d.2.property ((R.same_source left).symm.trans (R.same_source right))).elim
  · exact (R.ne e.2.property ((R.same_source left).trans (R.same_source right).symm)).elim
  · have ee : l = i := Sum.inr.inj (R.same_source left)
    subst l
    have bb : b = a := R.split_unique h left
    subst b
    rw [(O.inside i h a).corner_parity eq]

theorem Dye.unique (h : O.Dye D u v x b) (k : O.Dye D l m x c) : b = c := by
  obtain ⟨W,w,hw⟩ := h.window
  obtain ⟨V,t,hv⟩ := k.window
  have mem := O.window_sub t hv
  have ne := R.step_ne (O.window_step t)
  rcases (O.window_parents w hw l).mp mem.1 with rfl|rfl <;>
    rcases (O.window_parents w hw m).mp mem.2 with rfl|rfl
  · exact (ne rfl).elim
  · exact h.same k
  · exact h.same k.reverse
  · exact (ne rfl).elim

#print axioms Dye
#print axioms Dye.window
#print axioms Dye.reverse
#print axioms Dye.same
#print axioms Dye.unique
end Peaks.Retained.RouteMarks.Openings
end
end PolyHex.Prescribed
