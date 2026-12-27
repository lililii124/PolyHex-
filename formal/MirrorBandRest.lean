import MirrorBandTraces

/-!
# The local residual covers for realized channels

The same choice of cover witnesses all interfaces, including every
ordered lateral triangle of the physical frusta. The precision
implication applies to that very choice of cover.
-/
namespace PolyHex.MirrorBand.Frustum
open Set Prescribed Cubical

theorem side_range (B : Frustum) {v : Fin 4 → X} {b i t}
    (h : Facet (Tet v) (Tri (B.side b i t))) :
    range (B.side b i t) ⊆ range v := by
  have sub := h.1.2.2.2.extremePoints_subset_extremePoints
  rw [Tri,FlagContact.simplex_vertices (B.side_indep b i t)] at sub
  exact sub.trans extremePoints_convexHull_subset

#print axioms side_range
end PolyHex.MirrorBand.Frustum

namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}
  {Y : Fin B.size → Frustum}

theorem Realized.cover (h : O.Realized b u B Y) :
    ∃ n : ℕ, ∃ L : TetCover n B.rest,
      (0 < n ∧ n ≤ 102 ∧ ∀ i, u.val.1 = .inr i → n ≤ 26) ∧
      O.Traced B L ∧ L.Preserve (p.piece R.split u) ∧
      (∀ j, L.Along (B.hex j).cell.body) ∧
      (∀ j d i t, ∃ k, Facet (Tet (L.v k)) (Tri ((Y j).side d i t))) ∧
      (A.Rational → r.Rational → L.Rational) := by
  cases h with
  | pyramid f T =>
    obtain ⟨L,tr,keep,along,sides,rat⟩ := O.turn_sides T (b f)
    refine ⟨_,L,⟨by split <;> decide,by split <;> decide,?_⟩,tr,keep,along,sides,rat⟩
    intro i hi
    rw [R.owner_parent] at hi
    exact (Sum.inl_ne_inr hi).elim
  | tetra _ _ P B num cell _ rings =>
    obtain ⟨L,tr,keep,along,sides,rat⟩ := tetra_sides P B num cell rings
    exact ⟨_,L,⟨by split <;> decide,by split <;> decide,fun _ _ => by split <;> decide⟩,
      tr,keep,along,fun _ => sides,rat⟩
  | idle u B _ num =>
    have one : ∃ C : TetCover 1 B.rest, O.Traced B C ∧ C.Preserve (p.piece R.split u) ∧
        (A.Rational → r.Rational → C.Rational) := by
      by_cases hr : r.Rational
      · obtain ⟨C,rat,tr,keep⟩ := B.idle_rational num hr
        exact ⟨C,tr,keep,fun _ _ => rat⟩
      · obtain ⟨C,tr,keep⟩ := B.idle_traced num
        exact ⟨C,tr,keep,fun _ hr' => (hr hr').elim⟩
    obtain ⟨L,tr,keep,rat⟩ := one
    have none (j : Fin B.size) : False := Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)
    exact ⟨1,L,⟨by decide,by decide,fun _ _ => by decide⟩,
      tr,keep,fun j => (none j).elim,fun j => (none j).elim,rat⟩

theorem Realized.side_range (_h : O.Realized b u B Y) {n} {L : TetCover n B.rest}
    (sides : ∀ j d i t, ∃ k, Facet (Tet (L.v k)) (Tri ((Y j).side d i t)))
    (j d i t) : ∃ k, range ((Y j).side d i t) ⊆ range (L.v k) := by
  obtain ⟨k,h⟩ := sides j d i t
  exact ⟨k,(Y j).side_range h⟩

#print axioms Realized.cover
#print axioms Realized.side_range
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
