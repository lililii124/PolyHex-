import ChannelRational

/-!
# Rational tetrahedral covers with all local contact conditions

Choose a single rational reference cover for the passage or pyramid
and apply the chart used by the installed frusta. An unused parent
keeps its original four prepared vertices.
-/
namespace PolyHex
open Set Cubical Prescribed

namespace Prescribed.Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split}

theorem Batch.map_aligned_rational (B : O.Batch u) {P H : Set X} {S : Set (Set X)} {n : ℕ}
    {C : TetCover n (closure (interior P \ H))} (skin : C.HasSkin S) (keep : C.Preserve P)
    (e : Projection.H ≃ₗ[ℝ] Projection.H) (pos : Projection.PositiveOn e.toLinearMap P)
    (rat : C.Rational) (re : PolyHex.Rational.RationalMap e.toLinearMap)
    (compact : IsCompact P) (sub : H ⊆ P) (cv : Convex ℝ P)
    (parent : Projection.F e.toLinearMap '' P = p.piece R.split u)
    (support : Projection.F e.toLinearMap '' H = B.support)
    (rings : ∀ {v D}, O.Trace u v D → ∀ k : Fin 7,
      D (some k) ∈ (fun W => Projection.F e.toLinearMap '' W) '' S)
    (frusta : ∀ j, ∃ W, W ⊆ P ∧ C.Along W ∧
      Projection.F e.toLinearMap '' W = (B.hex j).cell.body) :
    ∃ L : TetCover n B.rest, L.Rational ∧ O.Traced B L ∧ L.Preserve (p.piece R.split u) ∧
      ∀ j, L.Along (B.hex j).cell.body := by
  have along (j) : (C.mapRest e pos compact sub).Along (B.hex j).cell.body := by
    obtain ⟨W,inc,h,eq⟩ := frusta j
    rw [← eq]
    exact h.mapRest e pos compact sub inc
  have mapped : ∃ L : TetCover n (closure (interior (Projection.F e.toLinearMap '' P) \
      Projection.F e.toLinearMap '' H)),
      L.Rational ∧ L.HasSkin ((fun W => Projection.F e.toLinearMap '' W) '' S) ∧
      L.Preserve (Projection.F e.toLinearMap '' P) ∧ ∀ j, L.Along (B.hex j).cell.body :=
    ⟨_,rat.mapRest e re pos compact sub,skin.mapRest e pos compact sub,keep.mapRest e pos compact sub cv,along⟩
  rw [parent,support] at mapped
  obtain ⟨L,rl,h,pres,contact⟩ := mapped
  exact ⟨L,rl,fun tr k => h.2 _ (rings tr k),pres,contact⟩

theorem turn_aligned_rational (O : M.Openings A) {f : Fin F} (T : M.TurnChart A f)
    (d : Bool) (ha : A.Rational) (hr : r.Rational) :
    ∃ C : TetCover (if d then 81 else 102) (O.turnBatch T d).rest,
      C.Rational ∧ O.Traced (O.turnBatch T d) C ∧ C.Preserve (p.piece R.split (R.owner (R.leaf f))) ∧
      ∀ j, C.Along ((O.turnBatch T d).hex j).cell.body := by
  obtain ⟨C,rat,S,skin,rings,keep,along⟩ := rational_turn_reference d
  have support : Projection.F T.C.e.toLinearMap '' (⋃ i, Turns.band d i) =
      (O.turnBatch T d).support := by
    rw [image_iUnion]
    rfl
  refine (O.turnBatch T d).map_aligned_rational skin keep T.C.e T.positive rat
    (T.rational_map ha hr.grid) Turns.roof_compact
    (iUnion_subset (Turns.band_sub d)) Turns.roof_convex T.whole support ?_ ?_
  · intro v D tr k
    exact image_mono rings (O.turn_rings T tr k)
  · intro j
    exact ⟨Turns.band d j,Turns.band_sub d j,along j,rfl⟩

theorem Canonical.single_aligned_rational {B : O.Batch u} (h : O.Canonical b B)
    (num : B.size = 1) (ha : A.Rational) (hr : r.Rational) :
    ∃ n : ℕ, ∃ C : TetCover n B.rest, (n = 25 ∨ n = 26) ∧ C.Rational ∧ O.Traced B C ∧
      C.Preserve (p.piece R.split u) ∧ ∀ j, C.Along (B.hex j).cell.body := by
  rcases h with zero|⟨_,_,_,four,_⟩|⟨i,a,rfl,_,eq⟩
  · omega
  · omega
  have full (j : Fin B.size) : B.support = (B.hex j).cell.body := by
    refine Subset.antisymm (iUnion_subset ?_) (B.cell_sub j)
    intro k
    have same : k = j := Fin.ext (by omega)
    rw [same]
  obtain ⟨_,_,P,stage,tr⟩ := O.stage_rings i a
  obtain ⟨C,rat,S,skin,entry,exit,keep,along⟩ := rational_tetra_reference P.moving
  obtain ⟨L,rl,t,pres,contact⟩ := B.map_aligned_rational skin keep P.e P.realizes.positive
    rat (P.rational_map ha hr)
    (finite_range _).isCompact_convexHull (TetPassage.subset P.moving)
    (convex_convexHull ℝ _) P.body_image (stage.trans eq.symm)
    (fun tr' k => image_mono (union_subset entry exit) (tr tr' k))
    (fun j => ⟨_,TetPassage.subset P.moving,along,(stage.trans eq.symm).trans (full j)⟩)
  exact ⟨_,L,by split <;> simp,rl,t,pres,contact⟩

theorem Batch.idle_rational (B : O.Batch u) (num : B.size = 0) (hr : r.Rational) :
    ∃ C : TetCover 1 B.rest, C.Rational ∧ O.Traced B C ∧ C.Preserve (p.piece R.split u) := by
  obtain ⟨j,_,eq⟩ := B.idle_rest num
  have one : ∃ C : TetCover 1 B.rest, C.Rational ∧ C.Preserve (p.piece R.split u) := by
    have sub := B.rest_sub
    rw [eq] at sub ⊢
    refine ⟨TetCover.single (r.independent j.val),fun _ => hr j.val,?_⟩
    intro W _ face inc
    exact ⟨0,face.mono sub inc⟩
  obtain ⟨C,rat,pres⟩ := one
  exact ⟨C,rat,fun tr => (B.idle_no_trace num tr).elim,pres⟩

theorem Canonical.aligned_rational {B : O.Batch u} (h : O.Canonical b B)
    (placed : O.Placed b u B) (ha : A.Rational) (hr : r.Rational) :
    ∃ n : ℕ, ∃ C : TetCover n B.rest,
      (0 < n ∧ n ≤ 102 ∧ ∀ i, u.val.1 = .inr i → n ≤ 26) ∧
      C.Rational ∧ O.Traced B C ∧ C.Preserve (p.piece R.split u) ∧
      ∀ j, C.Along (B.hex j).cell.body := by
  cases placed with
  | pyramid f T =>
    obtain ⟨C,rat,tr,keep,along⟩ := O.turn_aligned_rational T (b f) ha hr
    refine ⟨_,C,⟨by split <;> decide,by split <;> decide,?_⟩,rat,tr,keep,along⟩
    intro i hi
    rw [R.owner_parent] at hi
    exact (Sum.inl_ne_inr hi).elim
  | tetra _ _ _ _ num _ =>
    obtain ⟨n,C,size,rat,tr,keep,along⟩ := h.single_aligned_rational num ha hr
    exact ⟨n,C,⟨by omega,by omega,fun _ _ => by omega⟩,rat,tr,keep,along⟩
  | idle _ B num =>
    obtain ⟨C,rat,tr,keep⟩ := B.idle_rational num hr
    refine ⟨1,C,⟨by decide,by decide,fun _ _ => by decide⟩,rat,tr,keep,?_⟩
    intro j
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)).elim

#print axioms Batch.map_aligned_rational
#print axioms turn_aligned_rational
#print axioms Canonical.single_aligned_rational
#print axioms Batch.idle_rational
#print axioms Canonical.aligned_rational
end Prescribed.Peaks.Retained.RouteMarks.Openings
end PolyHex
