import PlacedChannels

/-!
# Installing batches with their prescribed geometric supports

For a tetrahedral parent the chosen passage realizes the stage determined
by the two openings. For a pyramid the four cells use a single turn chart.
An unused parent has no selected trace in either direction.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

def Canonical {u : p.Part R.split} (O : M.Openings A) (b : Fin F → Bool)
    (B : O.Batch u) : Prop :=
  B.size = 0 ∨
  (∃ (f : Fin F) (T : M.TurnChart A f), R.owner (R.leaf f) = u ∧
    B.size = 4 ∧ B.support = T.region (b f)) ∨
  ∃ (i : p.Leftover) (a : R.Next (.inr i)), R.owner (R.port i a) = u ∧
    B.size = 1 ∧ B.support = O.stage i a

variable (O : M.Openings A) (b : Fin F → Bool)

theorem canonical_tet (i : p.Leftover) (a : R.Next (.inr i)) :
    ∃ B, O.Placed b (R.owner (R.port i a)) B ∧ O.Canonical b B := by
  obtain ⟨_,_,P,_,_,_,hp⟩ := O.stage_passage i a
  have eq := P.hex_body.trans hp
  let B : O.Batch (R.owner (R.port i a)) := {
    size := 1
    hex := fun _ => P.hex
    small := by decide
    inside := fun _ => eq.subset.trans (O.stage_sub i a)
    distinct := fun _ _ _ => Subsingleton.elim _ _
    meet := by
      intro j k
      change IsExtreme ℝ P.hex.cell.body (P.hex.cell.body ∩ P.hex.cell.body)
      rw [inter_self]
    contact := fun _ => O.stage_contact i a eq
    base := fun _ h => (Sum.inl_ne_inr (R.same_source h)).elim
    portal := by
      intro v hv
      obtain ⟨C,tr,fac⟩ := O.stage_portal i a hv
      exact ⟨0,C,tr,eq.symm ▸ fac⟩
    used := fun _ => ⟨R.port i a,rfl⟩ }
  refine ⟨B,.tetra i a P B rfl (fun _ => rfl),Or.inr (Or.inr ⟨i,a,rfl,rfl,?_⟩)⟩
  change (⋃ _ : Fin 1, P.hex.cell.body) = O.stage i a
  rw [iUnion_const,eq]

theorem canonical_place (u : p.Part R.split) :
    ∃ B, O.Placed b u B ∧ O.Canonical b B := by
  by_cases used : ∃ d, R.owner d = u
  · obtain ⟨d,rfl⟩ := used
    rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
    · obtain ⟨T⟩ := M.turn_chart A f
      exact ⟨_,.pyramid f T,Or.inr (Or.inl ⟨f,T,rfl,rfl,rfl⟩)⟩
    · exact O.canonical_tet b i a
  · obtain ⟨B,placed⟩ := O.place b u
    have zero : ¬ 0 < B.size := fun pos => used (B.active.mp pos)
    exact ⟨B,placed,Or.inl (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt zero))⟩

theorem canonical_install :
    ∃ N : O.Channels b, ∀ u, O.Canonical b (N.batch u) := by
  choose B placed canon using O.canonical_place b
  exact ⟨⟨B,placed⟩,canon⟩

variable {O b} {u v : p.Part R.split} {B : O.Batch u}

theorem Canonical.sizes (h : O.Canonical b B) :
    B.size = 0 ∨ B.size = 1 ∨ B.size = 4 := by
  rcases h with zero|⟨_,_,_,four,_⟩|⟨_,_,_,one,_⟩
  · exact Or.inl zero
  · exact Or.inr (Or.inr four)
  · exact Or.inr (Or.inl one)

theorem Canonical.small (h : O.Canonical b B) :
    B.size ≤ 4 ∧ ∀ i, u.val.1 = .inr i → B.size ≤ 1 := by
  refine ⟨B.small,?_⟩
  intro i hi
  rcases h with zero|⟨f,_,rfl,_⟩|⟨_,_,_,one,_⟩
  · exact zero.le.trans (Nat.zero_le _)
  · rw [R.owner_parent] at hi
    exact (Sum.inl_ne_inr hi).elim
  · exact one.le

theorem Batch.idle_no_trace (B : O.Batch u) (num : B.size = 0) {C} :
    ¬ O.Trace u v C := by
  intro tr
  obtain ⟨i,_⟩ := B.window (W := C none) ⟨C,tr,rfl⟩
  exact Nat.not_lt_zero _ (lt_of_lt_of_eq i.isLt num)

theorem Batch.idle_no_trace_rev (B : O.Batch u) (num : B.size = 0) {C} :
    ¬ O.Trace v u C := by
  intro tr
  obtain ⟨D,back,_⟩ := O.window_symm (W := C none) ⟨C,tr,rfl⟩
  exact B.idle_no_trace num back

#print axioms Canonical
#print axioms canonical_tet
#print axioms canonical_place
#print axioms canonical_install
#print axioms Canonical.sizes
#print axioms Canonical.small
#print axioms Batch.idle_no_trace
#print axioms Batch.idle_no_trace_rev
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
