import CapRelative
import OpeningKeys

/-!
# The closed part of an opening left by the passage

The seven closed triangles retain the boundary of the quadrilateral.
The points of the original triangle they omit are exactly the relative
interior of the cap, for either kind of selected interface.
-/
namespace PolyHex.Prescribed
open Set Cubical

namespace OpeningChart

variable {S : Set X} {x : X} {u : X → ℝ} (C : OpeningChart S x u)

theorem ring_closed (k : Fin 7) : IsClosed (C.ring k) := by
  have pos : Projection.PositiveOn C.e.toLinearMap (range (Aperture.ringPoints C.ref k)) :=
    fun _ hz => C.positive_on (Aperture.ring_sub C.ref k (subset_convexHull ℝ _ hz))
  rw [ring,Aperture.ring,Projection.image_convexHull pos,← range_comp]
  exact (finite_range _).isClosed_convexHull

theorem ring_eq_remainder : (⋃ k, C.ring k) = S \ Assembly.relativeInterior C.cap := by
  apply Subset.antisymm
  · refine iUnion_subset (fun k z hz => ⟨C.ring_sub k hz,?_⟩)
    intro hi
    obtain ⟨ex,proper⟩ := C.tile_contact none (some k) (by simp)
    have radial := Assembly.relative_radial hi
    apply proper
    intro y hy
    rcases radial.extend y hy with eq|⟨w,hw,seg⟩
    · exact eq ▸ hz
    exact (ex.2 hy hw ⟨radial.member,hz⟩ seg).1.2
  · rintro z ⟨hs,miss⟩
    by_contra away
    have cover : S = C.cap ∪ ⋃ k, C.ring k := C.image_tri.symm.trans (Aperture.image_cover _ _)
    have hz : z ∈ C.cap := (cover.subset hs).resolve_right away
    let c : affineSpan ℝ C.cap := ⟨z,subset_affineSpan ℝ _ hz⟩
    let j (w : affineSpan ℝ C.cap) : affineSpan ℝ S :=
      ⟨w.val,affineSpan_mono ℝ C.cap_sub w.property⟩
    have cont : Continuous j := continuous_subtype_val.subtype_mk _
    let U := interior ((↑) ⁻¹' S : Set (affineSpan ℝ S))
    have inside : j c ∈ U := by
      obtain ⟨v,hv,eq⟩ := C.cap_relative hz
      exact (show v = j c from Subtype.ext eq) ▸ hv
    have closed := isClosed_iUnion_of_finite C.ring_closed
    have sub : (j ⁻¹' U \ ((↑) ⁻¹' (⋃ k, C.ring k))) ⊆ (↑) ⁻¹' C.cap := by
      rintro w ⟨hw,out⟩
      have mem : j w ∈ ((↑) ⁻¹' S : Set (affineSpan ℝ S)) := interior_subset hw
      exact (cover.subset mem).resolve_right out
    exact miss ⟨c,interior_maximal sub
      ((isOpen_interior.preimage cont).sdiff (closed.preimage continuous_subtype_val))
      ⟨inside,away⟩,rfl⟩

#print axioms ring_closed
#print axioms ring_eq_remainder
end OpeningChart

namespace Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

theorem trace_remainder {i j C} (tr : O.Trace i j C) :
    (⋃ k : Fin 7, C (some k)) =
      (p.piece R.split i ∩ p.piece R.split j) \ Assembly.relativeInterior (C none) := by
  rcases tr with ⟨d,rfl,rfl,rfl⟩|⟨a,t,h,rfl,rfl,rfl⟩
  · rw [R.crossing]
    exact (O.outside d).ring_eq_remainder
  · exact (O.inside a h t).ring_eq_remainder

#print axioms trace_remainder
end Peaks.Retained.RouteMarks.Openings

end PolyHex.Prescribed
