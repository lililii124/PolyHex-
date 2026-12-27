import TraceStage
import Along

/-!
# Traced covers meeting the installed frusta

Each reference cover records how its tetrahedra meet every frustum.
The projection uses the same chart for the tetrahedra and for all the
frusta of that batch. Extremality of the resulting intersections is
asserted on the tetrahedral side.
-/
namespace PolyHex
open Set Cubical Prescribed

def ReferenceAligned : Prop :=
  (∀ m : Bool, ∃ C : TetCover (if m then 26 else 25)
      (closure (interior (Tet TetPassage.v) \ TetPassage.solid m)),
    ∃ S : Set (Set X), C.HasSkin S ∧
      range (Aperture.ring (TetPassage.entry m)) ⊆ S ∧
      range (Aperture.ring (TetPassage.exit m)) ⊆ S ∧ C.Preserve (Tet TetPassage.v) ∧
      C.Along (TetPassage.solid m)) ∧
  (∀ b : Bool, ∃ C : TetCover (if b then 81 else 102)
      (closure (interior Turns.roof \ ⋃ i, Turns.band b i)),
    ∃ S : Set (Set X), C.HasSkin S ∧ range (Aperture.ring Turns.exitTri) ⊆ S ∧
      C.Preserve Turns.roof ∧ ∀ j, C.Along (Turns.band b j))

theorem ReferenceAligned.traces (ref : ReferenceAligned) : ReferenceTraces := by
  constructor
  · intro m
    obtain ⟨C,S,skin,entry,exit,keep,_⟩ := ref.1 m
    exact ⟨C,S,skin,entry,exit,keep⟩
  · intro d
    obtain ⟨C,S,skin,exit,keep,_⟩ := ref.2 d
    exact ⟨C,S,skin,exit,keep⟩

#print axioms ReferenceAligned
#print axioms ReferenceAligned.traces

namespace Prescribed.Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split}

theorem Batch.map_aligned (B : O.Batch u) {P H : Set X} {S : Set (Set X)} {n : ℕ}
    {C : TetCover n (closure (interior P \ H))} (skin : C.HasSkin S) (keep : C.Preserve P)
    (e : Projection.H ≃ₗ[ℝ] Projection.H) (pos : Projection.PositiveOn e.toLinearMap P)
    (compact : IsCompact P) (sub : H ⊆ P) (cv : Convex ℝ P)
    (parent : Projection.F e.toLinearMap '' P = p.piece R.split u)
    (support : Projection.F e.toLinearMap '' H = B.support)
    (rings : ∀ {v D}, O.Trace u v D → ∀ k : Fin 7,
      D (some k) ∈ (fun W => Projection.F e.toLinearMap '' W) '' S)
    (frusta : ∀ j, ∃ W, W ⊆ P ∧ C.Along W ∧
      Projection.F e.toLinearMap '' W = (B.hex j).cell.body) :
    ∃ L : TetCover n B.rest, O.Traced B L ∧ L.Preserve (p.piece R.split u) ∧
      ∀ j, L.Along (B.hex j).cell.body := by
  have along (j) : (C.mapRest e pos compact sub).Along (B.hex j).cell.body := by
    obtain ⟨W,inc,h,eq⟩ := frusta j
    rw [← eq]
    exact h.mapRest e pos compact sub inc
  have mapped : ∃ L : TetCover n (closure (interior (Projection.F e.toLinearMap '' P) \
      Projection.F e.toLinearMap '' H)),
      L.HasSkin ((fun W => Projection.F e.toLinearMap '' W) '' S) ∧
      L.Preserve (Projection.F e.toLinearMap '' P) ∧ ∀ j, L.Along (B.hex j).cell.body :=
    ⟨_,skin.mapRest e pos compact sub,keep.mapRest e pos compact sub cv,along⟩
  rw [parent,support] at mapped
  obtain ⟨L,h,pres,contact⟩ := mapped
  exact ⟨L,fun tr k => h.2 _ (rings tr k),pres,contact⟩

theorem turn_aligned (O : M.Openings A) {f : Fin F} (T : M.TurnChart A f)
    (d : Bool) (ref : ReferenceAligned) :
    ∃ C : TetCover (if d then 81 else 102) (O.turnBatch T d).rest,
      O.Traced (O.turnBatch T d) C ∧ C.Preserve (p.piece R.split (R.owner (R.leaf f))) ∧
      ∀ j, C.Along ((O.turnBatch T d).hex j).cell.body := by
  obtain ⟨C,S,skin,rings,keep,along⟩ := ref.2 d
  have support : Projection.F T.C.e.toLinearMap '' (⋃ i, Turns.band d i) =
      (O.turnBatch T d).support := by
    rw [image_iUnion]
    rfl
  refine (O.turnBatch T d).map_aligned skin keep T.C.e T.positive Turns.roof_compact
    (iUnion_subset (Turns.band_sub d)) Turns.roof_convex T.whole support ?_ ?_
  · intro v D tr k
    exact image_mono rings (O.turn_rings T tr k)
  · intro j
    exact ⟨Turns.band d j,Turns.band_sub d j,along j,rfl⟩

theorem Canonical.single_aligned {B : O.Batch u} (h : O.Canonical b B)
    (num : B.size = 1) (ref : ReferenceAligned) :
    ∃ n : ℕ, ∃ C : TetCover n B.rest, (n = 25 ∨ n = 26) ∧ O.Traced B C ∧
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
  obtain ⟨C,S,skin,entry,exit,keep,along⟩ := ref.1 P.moving
  obtain ⟨L,t,pres,contact⟩ := B.map_aligned skin keep P.e P.realizes.positive
    (finite_range _).isCompact_convexHull (TetPassage.subset P.moving)
    (convex_convexHull ℝ _) P.body_image (stage.trans eq.symm)
    (fun tr' k => image_mono (union_subset entry exit) (tr tr' k))
    (fun j => ⟨_,TetPassage.subset P.moving,along,(stage.trans eq.symm).trans (full j)⟩)
  exact ⟨_,L,by split <;> simp,t,pres,contact⟩

theorem Canonical.aligned {B : O.Batch u} (h : O.Canonical b B)
    (placed : O.Placed b u B) (ref : ReferenceAligned) :
    ∃ n : ℕ, ∃ C : TetCover n B.rest,
      (0 < n ∧ n ≤ 102 ∧ ∀ i, u.val.1 = .inr i → n ≤ 26) ∧
      O.Traced B C ∧ C.Preserve (p.piece R.split u) ∧
      ∀ j, C.Along (B.hex j).cell.body := by
  cases placed with
  | pyramid f T =>
    obtain ⟨C,tr,keep,along⟩ := O.turn_aligned T (b f) ref
    refine ⟨_,C,⟨by split <;> decide,by split <;> decide,?_⟩,tr,keep,along⟩
    intro i hi
    rw [R.owner_parent] at hi
    exact (Sum.inl_ne_inr hi).elim
  | tetra _ _ _ _ num _ =>
    obtain ⟨n,C,size,tr,keep,along⟩ := h.single_aligned num ref
    exact ⟨n,C,⟨by omega,by omega,fun _ _ => by omega⟩,tr,keep,along⟩
  | idle _ B num =>
    obtain ⟨C,tr,keep⟩ := B.idle_traced num
    refine ⟨1,C,⟨by decide,by decide,fun _ _ => by decide⟩,tr,keep,?_⟩
    intro j
    exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)).elim

#print axioms Batch.map_aligned
#print axioms turn_aligned
#print axioms Canonical.single_aligned
#print axioms Canonical.aligned
end Prescribed.Peaks.Retained.RouteMarks.Openings
end PolyHex
