import ColorFrustum
import TraceRings
import ChannelMesh

/-!
# Simultaneous realization of the frusta of a batch

Each nonempty batch carries the very chart that realizes the solids
and their physical columns. The same passage also transports the ring
triangles on every selected interface.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  (O : M.Openings A)

inductive Realized (b : Fin F → Bool) :
    (u : p.Part R.split) → (B : O.Batch u) → (Fin B.size → Frustum) → Prop where
  | pyramid (f : Fin F) (T : M.TurnChart A f) :
      Realized b (R.owner (R.leaf f)) (O.turnBatch T (b f)) (T.frustum (b f))
  | tetra (i : p.Leftover) (a : R.Next (.inr i)) {S : Set X} {y : Mark S}
      (P : M.Passage A i a y) (B : O.Batch (R.owner (R.port i a)))
      (num : B.size = 1) (cell : ∀ j, B.hex j = P.hex) (stage : P.region = O.stage i a)
      (rings : ∀ {v D}, O.Trace (R.owner (R.port i a)) v D → ∀ k : Fin 7, D (some k) ∈
        (fun W => Projection.F P.e.toLinearMap '' W) ''
          (range (Aperture.ring (TetPassage.entry P.moving)) ∪
            range (Aperture.ring (TetPassage.exit P.moving)))) :
      Realized b (R.owner (R.port i a)) B (fun _ => P.frustum)
  | idle (u) (B : O.Batch u) (Y : Fin B.size → Frustum) (num : B.size = 0) :
      Realized b u B Y

variable {O} {b : Fin F → Bool} {u : p.Part R.split} {B : O.Batch u}
  {Y : Fin B.size → Frustum}

theorem Realized.placed (h : O.Realized b u B Y) : O.Placed b u B := by
  cases h with
  | pyramid f T => exact .pyramid f T
  | tetra i a P B num cell _ _ => exact .tetra i a P B num cell
  | idle _ B _ num => exact .idle _ B num

theorem Realized.canonical (h : O.Realized b u B Y) : O.Canonical b B := by
  cases h with
  | pyramid f T => exact Or.inr (Or.inl ⟨f,T,rfl,rfl,rfl⟩)
  | tetra i a P B num cell stage _ =>
    refine Or.inr (Or.inr ⟨i,a,rfl,num,?_⟩)
    haveI : Nonempty (Fin B.size) := ⟨⟨0,by omega⟩⟩
    simp only [Batch.support,cell,P.hex_body,stage,iUnion_const]
  | idle _ _ _ num => exact Or.inl num

theorem Realized.coordinates (h : O.Realized b u B Y) (j : Fin B.size) :
    hull (Y j).x (Y j).y = (B.hex j).cell.body ∧
    (Y j).x = ((B.hex j).face 4).v ∧ (Y j).y = ((B.hex j).face 5).v := by
  cases h with
  | pyramid f T =>
    exact ⟨T.frustum_body _ _,T.frustum_x _ _,T.frustum_y _ _⟩
  | tetra _ _ P _ _ cell _ _ =>
    rw [cell j]
    exact ⟨P.frustum_body,P.frustum_x,P.frustum_y⟩
  | idle _ _ _ num => exact (Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)).elim

#print axioms Realized
#print axioms Realized.placed
#print axioms Realized.canonical
#print axioms Realized.coordinates
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
