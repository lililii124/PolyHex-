import MappedSkin
import LocalRest
import CanonicalPlacement
import SelectedRest
import PreserveFaces
import TraceRings

/-!
# Covers with all seven facets at each selected opening

Choose the reference tetrahedra and their boundary facets together.
Transporting this same cover preserves the surviving parent faces
and gives the required facets for every ordered trace of the batch.
-/
namespace PolyHex
open Set Cubical Prescribed

def ReferenceTraces : Prop :=
  (∀ m : Bool, ∃ C : TetCover (if m then 26 else 25)
      (closure (interior (Tet TetPassage.v) \ TetPassage.solid m)),
    ∃ S : Set (Set X), C.HasSkin S ∧
      range (Aperture.ring (TetPassage.entry m)) ⊆ S ∧
      range (Aperture.ring (TetPassage.exit m)) ⊆ S ∧ C.Preserve (Tet TetPassage.v)) ∧
  (∀ b : Bool, ∃ C : TetCover (if b then 81 else 102)
      (closure (interior Turns.roof \ ⋃ i, Turns.band b i)),
    ∃ S : Set (Set X), C.HasSkin S ∧ range (Aperture.ring Turns.exitTri) ⊆ S ∧
      C.Preserve Turns.roof)

theorem ReferenceTraces.tets (ref : ReferenceTraces) : ReferenceTets := by
  constructor
  · intro m
    obtain ⟨C,_⟩ := ref.1 m
    exact ⟨C⟩
  · intro d
    obtain ⟨C,_⟩ := ref.2 d
    exact ⟨C⟩

#print axioms ReferenceTraces
#print axioms ReferenceTraces.tets

namespace Prescribed.Peaks.Retained.RouteMarks.Openings
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} {O : M.Openings A}
  {b : Fin F → Bool} {u : p.Part R.split}

theorem Batch.map_traced (B : O.Batch u) {P H : Set X} {S : Set (Set X)} {n : ℕ}
    {C : TetCover n (closure (interior P \ H))} (skin : C.HasSkin S) (keep : C.Preserve P)
    (e : Projection.H ≃ₗ[ℝ] Projection.H) (pos : Projection.PositiveOn e.toLinearMap P)
    (compact : IsCompact P) (sub : H ⊆ P) (cv : Convex ℝ P)
    (parent : Projection.F e.toLinearMap '' P = p.piece R.split u)
    (support : Projection.F e.toLinearMap '' H = B.support)
    (rings : ∀ {v D}, O.Trace u v D → ∀ k : Fin 7,
      D (some k) ∈ (fun W => Projection.F e.toLinearMap '' W) '' S) :
    ∃ L : TetCover n B.rest, O.Traced B L ∧ L.Preserve (p.piece R.split u) := by
  have mapped : ∃ L : TetCover n (closure (interior (Projection.F e.toLinearMap '' P) \
      Projection.F e.toLinearMap '' H)),
      L.HasSkin ((fun W => Projection.F e.toLinearMap '' W) '' S) ∧
      L.Preserve (Projection.F e.toLinearMap '' P) :=
    ⟨_,skin.mapRest e pos compact sub,keep.mapRest e pos compact sub cv⟩
  rw [parent,support] at mapped
  obtain ⟨L,h,pres⟩ := mapped
  exact ⟨L,fun tr k => h.2 _ (rings tr k),pres⟩

theorem Batch.idle_traced (B : O.Batch u) (num : B.size = 0) :
    ∃ C : TetCover 1 B.rest, O.Traced B C ∧ C.Preserve (p.piece R.split u) := by
  obtain ⟨j,_,eq⟩ := B.idle_rest num
  have one : ∃ C : TetCover 1 B.rest, C.Preserve (p.piece R.split u) := by
    have sub := B.rest_sub
    rw [eq] at sub ⊢
    refine ⟨TetCover.single (r.independent j.val),?_⟩
    intro W _ face inc
    exact ⟨0,face.mono sub inc⟩
  obtain ⟨C,pres⟩ := one
  exact ⟨C,fun tr => (B.idle_no_trace num tr).elim,pres⟩

theorem Batch.turn_traced {f : Fin F} (B : O.Batch (R.owner (R.leaf f)))
    (T : M.TurnChart A f) (d : Bool) (eq : B.support = T.region d) (ref : ReferenceTraces) :
    ∃ C : TetCover (if d then 81 else 102) B.rest, O.Traced B C ∧
      C.Preserve (p.piece R.split (R.owner (R.leaf f))) := by
  obtain ⟨C,S,skin,rings,keep⟩ := ref.2 d
  have support : Projection.F T.C.e.toLinearMap '' (⋃ i, Turns.band d i) = B.support := by
    rw [eq,image_iUnion]
    rfl
  refine B.map_traced skin keep T.C.e T.positive Turns.roof_compact
    (iUnion_subset (Turns.band_sub d)) Turns.roof_convex T.whole support ?_
  intro v D tr k
  exact image_mono rings (O.turn_rings T tr k)

theorem Batch.stage_traced {i : p.Leftover} {a : R.Next (.inr i)}
    (B : O.Batch (R.owner (R.port i a))) (eq : B.support = O.stage i a)
    (ref : ReferenceTraces) :
    ∃ n : ℕ, ∃ C : TetCover n B.rest, (n = 25 ∨ n = 26) ∧ O.Traced B C ∧
      C.Preserve (p.piece R.split (R.owner (R.port i a))) := by
  obtain ⟨_,_,P,stage,tr⟩ := O.stage_rings i a
  obtain ⟨C,S,skin,entry,exit,keep⟩ := ref.1 P.moving
  obtain ⟨L,t,pres⟩ := B.map_traced skin keep P.e P.realizes.positive
    (finite_range _).isCompact_convexHull (TetPassage.subset P.moving)
    (convex_convexHull ℝ _) P.body_image (stage.trans eq.symm)
    (fun h k => image_mono (union_subset entry exit) (tr h k))
  exact ⟨_,L,by split <;> simp,t,pres⟩

theorem Canonical.traced {B : O.Batch u} (canon : O.Canonical b B) (ref : ReferenceTraces) :
    ∃ n : ℕ, ∃ C : TetCover n B.rest,
      (0 < n ∧ n ≤ 102 ∧ ∀ i, u.val.1 = .inr i → n ≤ 26) ∧
      O.Traced B C ∧ C.Preserve (p.piece R.split u) := by
  rcases canon with num|⟨f,T,rfl,_,eq⟩|⟨i,a,rfl,_,eq⟩
  · obtain ⟨C,tr,keep⟩ := B.idle_traced num
    exact ⟨1,C,⟨by decide,by decide,fun _ _ => by decide⟩,tr,keep⟩
  · obtain ⟨C,tr,keep⟩ := B.turn_traced T (b f) eq ref
    refine ⟨_,C,⟨by split <;> decide,by split <;> decide,?_⟩,tr,keep⟩
    intro j hj
    rw [R.owner_parent] at hj
    exact (Sum.inl_ne_inr hj).elim
  · obtain ⟨n,C,num,tr,keep⟩ := B.stage_traced eq ref
    exact ⟨n,C,⟨by omega,by omega,fun _ _ => by omega⟩,tr,keep⟩

#print axioms Batch.map_traced
#print axioms Batch.idle_traced
#print axioms Batch.turn_traced
#print axioms Batch.stage_traced
#print axioms Canonical.traced
end Prescribed.Peaks.Retained.RouteMarks.Openings
end PolyHex
