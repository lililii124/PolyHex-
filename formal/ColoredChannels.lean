import ColorRings

/-!
# Installing consistently colored frusta in all parents

Every selected passage and pyramid turn records one chart for its
geometry, its ring triangles and its physical column labels. The
resulting zero-edge predicate is shared by all residual tetrahedra.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical MirrorBand
noncomputable section
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}
  (O : M.Openings A)

variable {E : Marking Q} (D : M.Phases E)

def Colorable (u : p.Part R.split) : Prop :=
  ∃ (B : O.Batch u) (Y : Fin B.size → Frustum) (l : X → Bool),
    O.Realized D.pyr u B Y ∧
    ∀ C, O.Local D u l C → ∀ j, Marking.Columns E C (Y j).x (Y j).y

theorem colorable_tet (i : p.Leftover) (a : R.Next (.inr i)) :
    O.Colorable D (R.owner (R.port i a)) := by
  obtain ⟨_,_,P,fits,stage,rings⟩ := O.colored_rings D i a
  have eq := P.hex_body.trans stage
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
  exact ⟨B,fun _ => P.frustum,P.color D,
    .tetra i a P B rfl (fun _ => rfl) stage rings,
    fun _ h _ => P.projected_columns O D fits h⟩

theorem colorable (u : p.Part R.split) : O.Colorable D u := by
  by_cases used : ∃ d, R.owner d = u
  · obtain ⟨d,rfl⟩ := used
    rcases R.dart_cases d with ⟨f,rfl⟩|⟨i,a,rfl⟩
    · obtain ⟨T⟩ := M.turn_chart A f
      exact ⟨O.turnBatch T (D.pyr f),T.frustum (D.pyr f),T.color D,.pyramid f T,
        fun _ h j => T.projected_columns O D h j⟩
    · exact O.colorable_tet D i a
  · obtain ⟨B,_⟩ := O.place D.pyr u
    have zero : ¬ 0 < B.size := fun pos => used (B.active.mp pos)
    have empty (j : Fin B.size) : False := zero (Nat.zero_lt_of_lt j.isLt)
    exact ⟨B,fun j => (empty j).elim,fun _ => false,
      .idle u B _ (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt zero)),fun _ _ j => (empty j).elim⟩

theorem colored_install (E : Marking Q) :
    ∃ (b : Fin F → Bool) (N : O.Channels b) (C : X → Bool) (Y : N.Index → Frustum),
      (∀ x ∈ frontier K, C x = false) ∧
      (∀ u, O.Canonical b (N.batch u)) ∧
      (∀ u, O.Realized b u (N.batch u) (fun j => Y ⟨u,j⟩)) ∧
      ∀ i, Marking.Columns E C (Y i).x (Y i).y := by
  obtain ⟨L⟩ := M.phases E
  have exists_data (u : p.Part R.split) :
      ∃ (B : O.Batch u) (Y : Fin B.size → Frustum) (l : X → Bool),
        O.Realized L.pyr u B Y ∧
        ∀ C, O.Local L u l C → ∀ j, Marking.Columns E C (Y j).x (Y j).y :=
    O.colorable L u
  choose B Y localColor good using exists_data
  obtain ⟨C,skin,localEq⟩ := O.local_glue L localColor
  let N : O.Channels L.pyr := ⟨B,fun u => (good u).1.placed⟩
  exact ⟨L.pyr,N,C,fun i => Y i.1 i.2,skin,fun u => (good u).1.canonical,
    fun u => (good u).1,fun i => (good i.1).2 C (localEq i.1) i.2⟩

#print axioms Colorable
#print axioms colorable_tet
#print axioms colorable
#print axioms colored_install
end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
