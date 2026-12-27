import MirrorBandRealized
import MirrorBandSource
import MirrorBandTemplateRest
import TraceRational

/-!
# A simultaneous trace theorem for one parent

The image of each template side triangle is a facet of a tetrahedron
of the same residual cover that realizes the rings.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}
  {Y : Fin B.size → Frustum}

theorem Batch.map_sides (B : O.Batch u) (Y : Fin B.size → Frustum)
    {P H : Set X} {S : Set (Set X)} {n : ℕ}
    {C : TetCover n (closure (interior P \ H))} (skin : C.HasSkin S) (keep : C.Preserve P)
    (e : Projection.H ≃ₗ[ℝ] Projection.H) (pos : Projection.PositiveOn e.toLinearMap P)
    (rat : C.Rational) (re : A.Rational → r.Rational → PolyHex.Rational.RationalMap e.toLinearMap)
    (compact : IsCompact P) (sub : H ⊆ P) (cv : Convex ℝ P)
    (parent : Projection.F e.toLinearMap '' P = p.piece R.split u)
    (support : Projection.F e.toLinearMap '' H = B.support)
    (rings : ∀ {v D}, O.Trace u v D → ∀ k : Fin 7,
      D (some k) ∈ (fun W => Projection.F e.toLinearMap '' W) '' S)
    (frusta : ∀ j, ∃ W, W ⊆ P ∧ C.Along W ∧
      Projection.F e.toLinearMap '' W = (B.hex j).cell.body)
    (sides : ∀ j d i t, Tri ((Y j).side d i t) ∈
      (fun W => Projection.F e.toLinearMap '' W) '' S) :
    ∃ L : TetCover n B.rest, O.Traced B L ∧ L.Preserve (p.piece R.split u) ∧
      (∀ j, L.Along (B.hex j).cell.body) ∧
      (∀ j d i t, ∃ k, Facet (Tet (L.v k)) (Tri ((Y j).side d i t))) ∧
      (A.Rational → r.Rational → L.Rational) := by
  have along (j) : (C.mapRest e pos compact sub).Along (B.hex j).cell.body := by
    obtain ⟨W,inc,h,eq⟩ := frusta j
    rw [← eq]
    exact h.mapRest e pos compact sub inc
  have mapped : ∃ L : TetCover n (closure (interior (Projection.F e.toLinearMap '' P) \
      Projection.F e.toLinearMap '' H)),
      L.HasSkin ((fun W => Projection.F e.toLinearMap '' W) '' S) ∧
      L.Preserve (Projection.F e.toLinearMap '' P) ∧
      (∀ j, L.Along (B.hex j).cell.body) ∧
      (A.Rational → r.Rational → L.Rational) :=
    ⟨_,skin.mapRest e pos compact sub,keep.mapRest e pos compact sub cv,along,
      fun ha hr => rat.mapRest e (re ha hr) pos compact sub⟩
  rw [parent,support] at mapped
  obtain ⟨L,h,pres,contact,rl⟩ := mapped
  exact ⟨L,fun tr k => h.2 _ (rings tr k),pres,contact,
    fun j d i t => h.2 _ (sides j d i t),rl⟩

theorem turn_sides (O : M.Openings A) {f : Fin F} (T : M.TurnChart A f) (d : Bool) :
    ∃ C : TetCover (if d then 81 else 102) (O.turnBatch T d).rest,
      O.Traced (O.turnBatch T d) C ∧ C.Preserve (p.piece R.split (R.owner (R.leaf f))) ∧
      (∀ j, C.Along ((O.turnBatch T d).hex j).cell.body) ∧
      (∀ j a i t, ∃ k, Facet (Tet (C.v k)) (Tri ((T.frustum d j).side a i t))) ∧
      (A.Rational → r.Rational → C.Rational) := by
  obtain ⟨C,rat,skin,keep,along⟩ := turn_cover d
  have support : Projection.F T.C.e.toLinearMap '' (⋃ i, Turns.band d i) =
      (O.turnBatch T d).support := by
    rw [image_iUnion]
    rfl
  refine (O.turnBatch T d).map_sides (T.frustum d) skin keep T.C.e T.positive rat
    (fun ha hr => T.rational_map ha hr.grid) Turns.roof_compact
    (iUnion_subset (Turns.band_sub d)) Turns.roof_convex T.whole support ?_ ?_ ?_
  · intro v D tr k
    exact image_mono (MirrorBand.turn_rings d) (O.turn_rings T tr k)
  · exact fun j => ⟨Turns.band d j,Turns.band_sub d j,along j,rfl⟩
  · intro j a i t
    exact image_mono ((subset_iUnion (fun l : Fin 4 =>
      TileCert.lateral (Turns.layer d l.castSucc) (Turns.layer d l.succ)
        (if l = 0 then 12 else 1)) j).trans subset_union_right)
      ((turnData d j).place_lateral T.C.e (T.frustum_pos d j) a i t)

theorem tetra_sides {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S}
    (P : M.Passage A i a y) (B : O.Batch (R.owner (R.port i a)))
    (num : B.size = 1) (cell : ∀ j, B.hex j = P.hex)
    (rings : ∀ {v D}, O.Trace (R.owner (R.port i a)) v D → ∀ k : Fin 7, D (some k) ∈
      (fun W => Projection.F P.e.toLinearMap '' W) ''
        (range (Aperture.ring (TetPassage.entry P.moving)) ∪
          range (Aperture.ring (TetPassage.exit P.moving)))) :
    ∃ C : TetCover (if P.moving then 26 else 25) B.rest,
      O.Traced B C ∧ C.Preserve (p.piece R.split (R.owner (R.port i a))) ∧
      (∀ j, C.Along (B.hex j).cell.body) ∧
      (∀ d l t, ∃ k, Facet (Tet (C.v k)) (Tri (P.frustum.side d l t))) ∧
      (A.Rational → r.Rational → C.Rational) := by
  obtain ⟨C,rat,skin,keep,along⟩ := tetra_cover P.moving
  haveI : Nonempty (Fin B.size) := ⟨⟨0,by omega⟩⟩
  have support : Projection.F P.e.toLinearMap '' TetPassage.solid P.moving = B.support := by
    simp only [Batch.support,cell,P.hex_body,iUnion_const]
    rfl
  have cells (j) : Projection.F P.e.toLinearMap '' TetPassage.solid P.moving =
      (B.hex j).cell.body := by
    rw [cell,P.hex_body]
    rfl
  obtain ⟨L,tr,pres,contact,sides,rl⟩ := B.map_sides (fun _ => P.frustum) skin keep
    P.e P.realizes.positive rat P.rational_map (finite_range _).isCompact_convexHull
    (TetPassage.subset P.moving) (convex_convexHull ℝ _) P.body_image support
    (fun tr' k => image_mono (tetra_rings P.moving) (rings tr' k))
    (fun j => ⟨_,TetPassage.subset P.moving,along,cells j⟩)
    (fun _ d l t => image_mono subset_union_right
      ((tetData P.moving).place_lateral P.e P.frustum_pos d l t))
  exact ⟨L,tr,pres,contact,sides ⟨0,by omega⟩,rl⟩

#print axioms Batch.map_sides
#print axioms turn_sides
#print axioms tetra_sides
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
