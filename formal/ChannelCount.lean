import ChannelMesh
import ParentCount

/-!
# Size of the partial mesh of channels

Every occupied parent contributes one cell. A pyramid contributes
three additional cells. This accounting is prior to any compatible
refinement along a lateral face.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}

namespace Retained.RouteMarks.Openings
variable {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)

variable {O} {b : Fin F → Bool}
open scoped Classical

theorem Placed.count {u : p.Part R.split} {B : O.Batch u} (h : O.Placed b u B) :
    B.size = (if u ∈ range R.owner then 1 else 0) +
      3 * (if u ∈ range (fun f => R.owner (R.leaf f)) then 1 else 0) := by
  cases h with
  | pyramid f T =>
    rw [O.turnBatch_size,if_pos (mem_range_self (R.leaf f)),
      if_pos (show R.owner (R.leaf f) ∈ range (fun g => R.owner (R.leaf g)) from ⟨f,rfl⟩)]
  | tetra i a P B n cell =>
    have ne : R.owner (R.port i a) ∉ range (fun g => R.owner (R.leaf g)) := by
      rintro ⟨_,eq⟩
      exact Sum.inl_ne_inr (R.same_source eq)
    rw [n,if_pos (mem_range_self _),if_neg ne]
  | idle u B n =>
    have none : u ∉ range R.owner := fun e => Nat.ne_of_gt (B.active.mpr e) n
    have noLeaf : u ∉ range (fun f => R.owner (R.leaf f)) := by
      rintro ⟨f,hf⟩
      exact none ⟨_,hf⟩
    rw [n,if_neg none,if_neg noLeaf]

namespace Channels
variable (N : O.Channels b)

private theorem count_range {ι J : Type} [Fintype ι] (f : J → ι) [DecidablePred (fun x => x ∈ range f)] :
    (∑ i, if i ∈ range f then 1 else 0) = Nat.card (range f) := by
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]

theorem count : Nat.card N.Index = Nat.card (range R.owner) + 3*F := by
  letI := Fintype.ofFinite (p.Part R.split)
  have inj : Function.Injective (fun f => R.owner (R.leaf f)) :=
    fun _ _ e => Sum.inl.inj (R.same_source e)
  have sum : Nat.card N.Index = ∑ u, (N.batch u).size := by
    rw [Nat.card_eq_fintype_card,Fintype.card_sigma]
    simp only [Fintype.card_fin]
  rw [sum]
  simp_rw [fun u => (N.placed u).count]
  rw [Finset.sum_add_distrib,← Finset.mul_sum,count_range R.owner,count_range (fun f => R.owner (R.leaf f)),
    Nat.card_range_of_injective inj,Nat.card_eq_fintype_card (α := Fin F),Fintype.card_fin]

theorem bound {T : ℕ} (t : Compatible Q diag T) (hu : U ≤ 8*T + 2*F) :
    Nat.card N.Index ≤ 19*T := by
  have le : Nat.card (range R.owner) ≤ Nat.card (p.Part R.split) :=
    Nat.card_le_card_of_injective _ (Subtype.val_injective (p := fun i => i ∈ range R.owner))
  rw [N.count]
  have parents := R.piece_budget t hu
  have faces := t.face_bound
  omega

#print axioms count
#print axioms bound
end Channels

#print axioms Placed.count

end Retained.RouteMarks.Openings
end PolyHex.Prescribed.Peaks
