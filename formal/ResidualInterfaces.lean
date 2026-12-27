import ResidualBoundary
import PrivateBase
import OpeningRemainder
import ChannelRegions

/-!
# Exact intersections of closed remainders

Two distinct parents retain their full common set unless their shared
triangle is selected. In that case the two closed remainders meet
precisely on the seven triangles surrounding the same aperture.
The perimeter of that aperture stays on both sides.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

variable {O} {b : Fin F → Bool} {u v : p.Part R.split} {W : Set X}

theorem Batch.miss_window (B : O.Batch u) (w : O.Window u v W) :
    Disjoint (Assembly.relativeInterior W) B.rest := by
  obtain ⟨i,fac⟩ := B.window w
  obtain ⟨j,e⟩ := ((B.hex i).listed W).mp fac
  subst W
  apply (B.hex i).terminal j (p.piece_convex _ _) (B.inside i) (B.cell_sub i)
  intro x hx
  obtain ⟨hu,hv⟩ := O.window_sub w hx
  exact ⟨subset_closure hu,fun hi => R.step_ne (O.window_step w)
    (p.piece_private R.split u x hi v hv).symm⟩

namespace Placed
variable {B : O.Batch u} (h : O.Placed b u B)
include h

theorem missing_window (ne : u ≠ v) {x : X}
    (hu : x ∈ p.piece R.split u) (hv : x ∈ p.piece R.split v) (miss : x ∉ B.rest) :
    ∃ W, O.Window u v W ∧ x ∈ Assembly.relativeInterior W := by
  have skin : x ∈ frontier (p.piece R.split u) :=
    ⟨subset_closure hu,fun hi => ne (p.piece_private R.split u x hi v hv).symm⟩
  have term : ∃ S, B.Terminal S ∧ x ∈ Assembly.relativeInterior S := by
    by_contra bad
    exact miss (h.exterior_eq.symm.subset ⟨skin,bad⟩).1
  obtain ⟨_,⟨i,f,_,rfl,_⟩,rel⟩ := term
  have radial := Assembly.relative_radial rel
  have inc := (B.hex i).face_sub f
  have mem := inc radial.member
  have all : ((B.hex i).face f).body ⊆ (B.hex i).cell.body ∩ p.piece R.split v := by
    intro y hy
    refine ⟨inc hy,?_⟩
    rcases radial.extend y hy with eq|⟨z,hz,line⟩
    · exact eq ▸ hv
    · have sub := inc.trans (B.inside i)
      exact ((p.piece_meet R.split u v).2 (sub hy) (sub hz) ⟨hu,hv⟩ line).1.2
  rcases O.classify (B.contact i) (B.inside i) ne mem hv with
    ⟨g,_,_,fg,sub⟩|⟨W,w,_,fw,eq⟩
  · have e := ((B.hex i).facet f).2 _ fg.1 (all.trans sub)
    rw [e] at all
    exact (ne (p.piece_base_unique R.split g u v
      (all.trans (inter_subset_left.trans (B.inside i))) (all.trans inter_subset_right))).elim
  · have e := ((B.hex i).facet f).2 _ fw.1 (all.trans eq.subset)
    exact ⟨W,w,e ▸ rel⟩

#print axioms missing_window
end Placed

namespace Channels
variable (N : O.Channels b)

theorem rest_on_window (w : O.Window u v W) :
    (N.batch u).rest ∩ (N.batch v).rest =
      (p.piece R.split u ∩ p.piece R.split v) \ Assembly.relativeInterior W := by
  have n := R.step_ne (O.window_step w)
  apply Subset.antisymm
  · rintro x ⟨hu,hv⟩
    exact ⟨⟨(N.batch u).rest_sub hu,(N.batch v).rest_sub hv⟩,
      fun hx => disjoint_left.mp ((N.batch u).miss_window w) hx hu⟩
  · rintro x ⟨⟨hu,hv⟩,miss⟩
    constructor
    · by_contra bad
      obtain ⟨V,t,hx⟩ := (N.placed u).missing_window n hu hv bad
      exact miss ((O.window_unique t w) ▸ hx)
    · by_contra bad
      obtain ⟨V,t,hx⟩ := (N.placed v).missing_window n.symm hv hu bad
      exact miss ((O.window_unique (O.window_symm t) w) ▸ hx)

theorem rest_trace {C} (tr : O.Trace u v C) :
    (N.batch u).rest ∩ (N.batch v).rest = ⋃ k : Fin 7, C (some k) :=
  (N.rest_on_window (W := C none) ⟨C,tr,rfl⟩).trans (O.trace_remainder tr).symm

theorem rest_untouched (ne : u ≠ v) (skip : ¬ R.Step u v) :
    (N.batch u).rest ∩ (N.batch v).rest = p.piece R.split u ∩ p.piece R.split v := by
  refine Subset.antisymm (inter_subset_inter (N.batch u).rest_sub (N.batch v).rest_sub) ?_
  rintro x ⟨hu,hv⟩
  constructor
  · by_contra bad
    obtain ⟨_,w,_⟩ := (N.placed u).missing_window ne hu hv bad
    exact skip (O.window_step w)
  · by_contra bad
    obtain ⟨_,w,_⟩ := (N.placed v).missing_window ne.symm hv hu bad
    exact skip (R.step_symm (O.window_step w))

#print axioms rest_on_window
#print axioms rest_trace
#print axioms rest_untouched
end Channels
#print axioms Batch.miss_window

end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
