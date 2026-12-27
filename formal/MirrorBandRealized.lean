import ColorRealized
import MirrorBandFits
import ChannelRational

/-!
# The realized frusta have the required charts and face labels
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}
  {Y : Fin B.size → Frustum}

theorem Realized.fits (h : O.Realized b u B Y) (j) : (Y j).Fits (B.hex j) := by
  cases h with
  | pyramid f T =>
    exact (turnData (b f) j).place_fits T.C.e (T.frustum_pos (b f) j)
      (Classical.choice (Turns.planes (b f) j)) (T.band_positive (b f) j)
  | tetra _ _ P _ _ cell _ _ =>
    rw [cell j]
    exact (tetData P.moving).place_fits P.e P.frustum_pos
      (Classical.choice (TetPassage.planes P.moving)) P.block_pos
  | idle _ _ _ num =>
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)).elim

theorem Realized.rational (h : O.Realized b u B Y) (ha : A.Rational)
    (hr : r.Rational) (j) : (Y j).Rational := by
  cases h with
  | pyramid f T =>
    exact (turnData (b f) j).place_rat T.C.e (T.frustum_pos (b f) j) (T.rational_map ha hr.grid)
  | tetra _ _ P _ _ _ _ _ =>
    exact (tetData P.moving).place_rat P.e P.frustum_pos (P.rational_map ha hr)
  | idle _ _ _ num =>
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)).elim

#print axioms Realized.fits
#print axioms Realized.rational
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
