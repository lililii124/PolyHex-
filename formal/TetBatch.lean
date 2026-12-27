import PassageBatch
import TetAssembly

/-!
# One actual passage cell in each used tetrahedral piece

At an unsplit parent the second opening leads through the other
inherited adjacency. In a split parent it leads to the paired child.
These are exactly the possible steps after entering this tetrahedron.
-/

namespace PolyHex.Prescribed.Peaks.Retained
open Set Cubical
open scoped Classical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames}

noncomputable def turnNeighbor (R : p.Retained s) (i : p.Leftover) (a : R.Next (.inr i)) :
    p.Part R.split :=
  if R.split i then R.owner (R.port i (R.mate i a))
  else R.owner (R.track.rev (R.port i (R.mate i a)))

theorem tet_steps (R : p.Retained s) (i : p.Leftover) (a : R.Next (.inr i)) {v}
    (h : R.Step (R.owner (R.port i a)) v) :
    v = R.owner (R.track.rev (R.port i a)) ∨ v = R.turnNeighbor i a := by
  rcases R.steps_from _ h with eq|⟨same,eq⟩|⟨diff,eq⟩
  · exact Or.inl eq
  · have no : ¬ R.split i := fun cut => R.mate_ne i a (R.split_unique cut same)
    rw [turnNeighbor,if_neg no]
    exact Or.inr eq
  · have cut : R.split i := by_contra fun no => diff (R.unsplit_pair no (R.mate i a) a)
    rw [turnNeighbor,if_pos cut]
    exact Or.inr eq

namespace RouteMarks.Openings
variable (O : M.Openings A) (i : p.Leftover) (a : R.Next (.inr i))

theorem start_trace : O.Trace (R.owner (R.port i a)) (R.owner (R.track.rev (R.port i a)))
    (O.outside (R.port i a)).tile :=
  Or.inl ⟨R.port i a,rfl,rfl,rfl⟩

theorem turn_trace : ∃ C, O.Trace (R.owner (R.port i a)) (R.turnNeighbor i a) C ∧
    C none = O.turnCap i a := by
  by_cases h : R.split i
  · rw [turnNeighbor,if_pos h,turnCap,dif_pos h]
    exact ⟨_,Or.inr ⟨i,a,h,rfl,rfl,rfl⟩,rfl⟩
  · rw [turnNeighbor,if_neg h,turnCap,dif_neg h]
    exact ⟨_,Or.inl ⟨_,R.unsplit_pair h (R.mate i a) a,rfl,rfl⟩,rfl⟩

theorem stage_contact {H : SolidHex} (eq : H.cell.body = O.stage i a) :
    O.Contact (R.owner (R.port i a)) H := by
  right
  intro x hx
  rw [eq,O.stage_trace] at hx
  rcases hx with first|last
  · refine ⟨_,_,O.start_trace i a,first,?_⟩
    rw [eq]
    exact (O.stage_facets i a).1
  · obtain ⟨C,tr,ce⟩ := O.turn_trace i a
    exact ⟨_,C,tr,ce.symm ▸ last,by rw [eq,ce]; exact (O.stage_facets i a).2⟩

theorem stage_portal {v} (h : R.Step (R.owner (R.port i a)) v) :
    ∃ C, O.Trace (R.owner (R.port i a)) v C ∧ Facet (O.stage i a) (C none) := by
  rcases R.tet_steps i a h with rfl|rfl
  · exact ⟨_,O.start_trace i a,(O.stage_facets i a).1⟩
  · obtain ⟨C,tr,ce⟩ := O.turn_trace i a
    exact ⟨C,tr,by rw [ce]; exact (O.stage_facets i a).2⟩

theorem tet_batch :
    ∃ B : O.Batch (R.owner (R.port i a)), B.size = 1 := by
  obtain ⟨H,eq,_,_⟩ := O.stage_hex i a
  refine ⟨⟨1,fun _ => H,by decide,?_,?_,?_,fun _ => O.stage_contact i a eq,
    ?_,?_,fun _ => ⟨R.port i a,rfl⟩⟩,rfl⟩
  · exact fun _ => eq.subset.trans (O.stage_sub i a)
  · exact fun _ _ _ => Subsingleton.elim _ _
  · intro j k
    change IsExtreme ℝ H.cell.body (H.cell.body ∩ H.cell.body)
    rw [inter_self]
  · intro f same
    exact (Sum.inl_ne_inr (R.same_source same)).elim
  · intro v hv
    obtain ⟨C,tr,fac⟩ := O.stage_portal i a hv
    exact ⟨0,C,tr,eq.symm ▸ fac⟩

#print axioms tet_steps
#print axioms start_trace
#print axioms turn_trace
#print axioms stage_contact
#print axioms stage_portal
#print axioms tet_batch

end RouteMarks.Openings
end PolyHex.Prescribed.Peaks.Retained
