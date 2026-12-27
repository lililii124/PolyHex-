import MappedRest
import PlacedChannels

/-!
# Tetrahedra in the closed remainder of each installed batch

Four reference covers suffice for the occupied parents. An idle parent
is an unsplit tetrahedron, since every pyramid and every child of a split
tetrahedron owns a retained incidence. Its entire body remains.
-/
namespace PolyHex
open Set Cubical Prescribed

/-- The two tetrahedral passages and the two turns in a pyramid. -/
def ReferenceTets : Prop :=
  (∀ m : Bool, Nonempty (TetCover (if m then 26 else 25)
    (closure (interior (Tet TetPassage.v) \ TetPassage.solid m)))) ∧
  (∀ b : Bool, Nonempty (TetCover (if b then 81 else 102)
    (closure (interior Turns.roof \ ⋃ i, Turns.band b i))))

def TetCover.single {v : Fin 4 → X} (hv : AffineIndependent ℝ v) : TetCover 1 (Tet v) where
  v := fun _ => v
  rank := fun _ => hv
  meet := by
    intro i j
    rw [inter_self]
  unique := fun _ _ _ => Subsingleton.elim _ _
  cover := iUnion_const _

#print axioms ReferenceTets
#print axioms TetCover.single

namespace Prescribed.Peaks.Retained.RouteMarks
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  {f : Fin F} {i : p.Leftover} {a : R.Next (.inr i)} {S : Set X} {y : Mark S}

theorem Passage.rest_tets (P : M.Passage A i a y) (h : ReferenceTets) :
    Nonempty (TetCover (if P.moving then 26 else 25)
      (Residue.rest (p.piece R.split (R.owner (R.port i a))) P.region)) := by
  obtain ⟨C⟩ := h.1 P.moving
  rw [← P.body_image]
  exact ⟨C.mapRest P.e P.realizes.positive (finite_range _).isCompact_convexHull
    (TetPassage.subset P.moving)⟩

theorem TurnChart.rest_tets (T : M.TurnChart A f) (d : Bool) (h : ReferenceTets) :
    Nonempty (TetCover (if d then 81 else 102)
      (Residue.rest (p.piece R.split (R.owner (R.leaf f))) (T.region d))) := by
  obtain ⟨C⟩ := h.2 d
  rw [← T.whole, TurnChart.region]
  unfold TurnChart.body
  rw [← image_iUnion]
  exact ⟨C.mapRest T.C.e T.positive Turns.roof_compact (iUnion_subset (Turns.band_sub d))⟩

#print axioms Passage.rest_tets
#print axioms TurnChart.rest_tets

namespace Openings
variable {O : M.Openings A} {u : p.Part R.split} {b : Fin F → Bool}

theorem Batch.idle_rest (B : O.Batch u) (num : B.size = 0) :
    ∃ j : p.Leftover, ¬ R.split j ∧ B.rest = Tet (r.vertices j.val) := by
  have unused (d : R.Dart) : R.owner d ≠ u :=
    fun eq => Nat.ne_of_gt (B.active.mpr ⟨d,eq⟩) num
  have empty : B.support = ∅ := by
    apply eq_empty_of_forall_not_mem
    intro x hx
    obtain ⟨j,_⟩ := (B.support_iff x).mp hx
    exact Nat.not_lt_zero _ (lt_of_lt_of_eq j.isLt num)
  have rest := B.rest_cover
  rw [empty,union_empty] at rest
  have eq := p.part_restore R.split u
  cases parent : u.val.1 with
  | inl g =>
    have no : ¬ p.Cut R.split u.val.1 := by rw [parent]; exact id
    rw [parent,u.property.resolve_left no] at eq
    exact (unused (R.leaf g) eq).elim
  | inr j =>
    rw [parent] at eq
    have no : ¬ R.split j := by
      intro cut
      obtain ⟨c,hc,_⟩ := R.all_children cut u.val.2
      exact unused _ (hc.trans eq)
    refine ⟨j,no,?_⟩
    rw [← rest, ← eq, p.port_unsplit R.split no]

namespace Placed

theorem idle_tets (B : O.Batch u) (num : B.size = 0) :
    Nonempty (TetCover 1 B.rest) := by
  obtain ⟨j,_,eq⟩ := B.idle_rest num
  rw [eq]
  exact ⟨TetCover.single (r.independent j.val)⟩

theorem tetra_tets (P : M.Passage A i a y) (B : O.Batch (R.owner (R.port i a)))
    (num : B.size = 1) (cell : ∀ j, B.hex j = P.hex) (h : ReferenceTets) :
    Nonempty (TetCover (if P.moving then 26 else 25) B.rest) := by
  have eq : B.support = P.hex.cell.body := by
    apply Subset.antisymm
    · exact iUnion_subset (fun j => by rw [cell j])
    · let j : Fin B.size := ⟨0,by rw [num]; decide⟩
      exact (cell j) ▸ B.cell_sub j
  rw [Batch.rest,eq,P.hex_body]
  exact P.rest_tets h

theorem pyramid_tets (O : M.Openings A) (T : M.TurnChart A f) (d : Bool)
    (h : ReferenceTets) :
    Nonempty (TetCover (if d then 81 else 102) (O.turnBatch T d).rest) :=
  T.rest_tets d h

theorem rest_tets_cases {B : O.Batch u} (placed : O.Placed b u B) (h : ReferenceTets) :
    ∃ n : ℕ, Nonempty (TetCover n B.rest) ∧
      ((B.size = 0 ∧ n = 1) ∨ (B.size = 1 ∧ (n = 25 ∨ n = 26)) ∨
        (B.size = 4 ∧ (n = 81 ∨ n = 102))) := by
  cases placed with
  | pyramid g T =>
    exact ⟨_,pyramid_tets O T (b g) h,Or.inr (Or.inr ⟨rfl,by split <;> simp⟩)⟩
  | tetra _ _ P B num cell =>
    exact ⟨_,tetra_tets P B num cell h,Or.inr (Or.inl ⟨num,by split <;> simp⟩)⟩
  | idle _ B num =>
    exact ⟨1,idle_tets B num,Or.inl ⟨num,rfl⟩⟩

theorem rest_tets {B : O.Batch u} (placed : O.Placed b u B) (h : ReferenceTets) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 102 ∧ Nonempty (TetCover n B.rest) := by
  obtain ⟨n,cover,sizes⟩ := placed.rest_tets_cases h
  exact ⟨n,by omega,by omega,cover⟩

#print axioms Batch.idle_rest
#print axioms idle_tets
#print axioms tetra_tets
#print axioms pyramid_tets
#print axioms rest_tets_cases
#print axioms rest_tets
end Placed

theorem Channels.rest_tets (N : O.Channels b) (h : ReferenceTets) (u : p.Part R.split) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 102 ∧ Nonempty (TetCover n (N.batch u).rest) :=
  (N.placed u).rest_tets h

#print axioms Channels.rest_tets
end Openings
end Prescribed.Peaks.Retained.RouteMarks
end PolyHex
