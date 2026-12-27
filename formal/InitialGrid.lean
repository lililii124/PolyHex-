import FlagCover
import FlagContact
import FlagPurity
import Refinement

/-!
# Initial tetrahedralization for all prescribed inputs

A chamber is subdivided by the centers of its nonempty faces. The centers
depend only on the geometric faces, so the same construction treats all
interface dimensions. No global center of visibility is required.
-/
namespace PolyHex.CutGrid.Planes
open Set Cubical Prescribed PlaneCut HullVertices
variable {K : Set X} {F q : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
variable (P : Planes Q diag)

abbrev Chamber := {s // Active K P.form P.offset s}
abbrev Chains (s : P.Chamber) := {A : Fin 4 → Set X // Flag (P.Region s.val) A}

def Keys := Σ s : P.Chamber, P.Chains s

theorem full_cover (D : Domain K) (s : P.Chamber) :
    P.Region s.val ⊆ FlagPurity.level (P.Region s.val) 4 := by
  have C := P.decomposition D
  have hc := C.compact _ s.property
  have cv := C.convex s.val
  have hf := C.vertices s.val
  have regular : P.Region s.val ⊆ closure (interior (P.Region s.val)) := by
    rw [C.strict_part,closure_strict _ _ _ (s.property.mono inter_subset_left)]
  refine FlagPurity.keep_full hc cv hf regular ?_
  intro x hx
  obtain ⟨n,A,flag,_,atx⟩ := FlagCover.cover _ _ _ hc hx
  have dim := flag_bound hc cv hf flag
  exact ⟨n,by omega,mem_iUnion₂.mpr ⟨A,flag,atx⟩⟩

theorem finite_keys (D : Domain K) : Finite P.Keys := by
  have C := P.decomposition D
  have inst (s : P.Chamber) : Finite (P.Chains s) :=
    (FlagPurity.finite_flags (C.compact _ s.property) (C.convex _) (C.vertices _) 4).to_subtype
  letI := inst
  unfold Keys
  infer_instance

noncomputable def points (p : P.Keys) : Fin 4 → X := fun i => center (p.2.val i)

theorem independent (D : Domain K) (p : P.Keys) : AffineIndependent ℝ (P.points p) :=
  flag_independent ((P.decomposition D).compact _ p.1.property)
    (cell_convex _ _ _) (finite_extreme _ _ _) p.2.property

theorem contained (D : Domain K) (p : P.Keys) :
    Tet (P.points p) ⊆ P.Region p.1.val :=
  FlagPurity.contained ((P.decomposition D).compact _ p.1.property)
    (cell_convex _ _ _) (finite_extreme _ _ _) p.2.property

theorem cover_all (D : Domain K) (x : X) :
    x ∈ K ↔ ∃ p : P.Keys, x ∈ Tet (P.points p) := by
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := mem_iUnion.mp ((P.decomposition D).cover.symm.subset hx)
    obtain ⟨A,hA,hit⟩ := mem_iUnion₂.mp (P.full_cover D s hs)
    exact ⟨⟨s,A,hA⟩,hit⟩
  · rintro ⟨p,hp⟩
    exact inside _ _ D P.on_frontier p.1.property (P.contained D p hp)

theorem injective (D : Domain K) : Function.Injective (fun p => Tet (P.points p)) := by
  have C := P.decomposition D
  rintro ⟨s,A,hA⟩ ⟨t,B,hB⟩ eq
  have hs := C.compact _ s.property
  have ht := C.compact _ t.property
  have same := FlagContact.unique hs (C.convex _) (C.vertices _) ht (C.convex _) (C.vertices _)
    (C.meet _ _) (C.meet _ _) hA hB eq
  subst B
  have eqst := C.distinct (a₁:=s) (a₂:=t)
    ((four_center hs (C.convex _) (C.vertices _) hA).symm.trans
      (four_center ht (C.convex _) (C.vertices _) hB))
  subst t
  rfl

theorem contact (D : Domain K) (p r : P.Keys) :
    IsExtreme ℝ (Tet (P.points p)) (Tet (P.points p) ∩ Tet (P.points r)) := by
  have C := P.decomposition D
  exact FlagContact.contact (C.compact _ p.1.property) (C.convex _) (C.vertices _)
    (C.compact _ r.1.property) (C.convex _) (C.vertices _)
    (C.meet _ _) (C.meet _ _) p.2.property r.2.property

theorem prescribed_trace (D : Domain K) (p : P.Keys) (j) :
    IsExtreme ℝ (Tet (P.points p)) (Tet (P.points p) ∩ Q.triangle diag j) := by
  have sub := P.contained D p
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz line
  have a := (P.trace p.1.val j).2 (sub hx) (sub hy) ⟨sub hz.1,hz.2⟩ line
  exact ⟨⟨hx,a.1.2⟩,hy,a.2.2⟩

theorem rational_points (D : Domain K) (r : Q.Rational) (p : P.Keys) (k) :
    RationalPoint (P.points p k) :=
  FlagPurity.point_rational ((P.decomposition D).compact _ p.1.property)
    (cell_convex _ _ _) (finite_extreme _ _ _) p.2.property (fun _ => P.rational_vertex r _) k

include P in
theorem enumerate (D : Domain K) :
    ∃ T : ℕ, ∃ t : Refined Q diag T, Q.Rational → t.Rational := by
  letI := P.finite_keys D
  obtain ⟨T,⟨e⟩⟩ := Finite.exists_equiv_fin P.Keys
  refine ⟨T,⟨P.points ∘ e.symm,fun _ => P.independent D _,
    (P.injective D).comp e.symm.injective,?_,fun i j => P.contact D _ _,
    fun i j => P.prescribed_trace D _ j⟩,fun r _ k => P.rational_points D r _ k⟩
  intro x
  rw [P.cover_all D x]
  constructor
  · rintro ⟨p,hp⟩
    exact ⟨e p,by simp only [Function.comp_apply,Equiv.symm_apply_apply]; exact hp⟩
  · rintro ⟨i,h⟩
    exact ⟨e.symm i,h⟩

#print axioms full_cover
#print axioms finite_keys
#print axioms independent
#print axioms contained
#print axioms cover_all
#print axioms injective
#print axioms contact
#print axioms prescribed_trace
#print axioms rational_points
#print axioms enumerate

end PolyHex.CutGrid.Planes

namespace PolyHex.Prescribed
open Cubical

/-- Section 2, through the initial subdivision. This is unconditional,
    including for nonconvex inputs with handles and cavities. The boundary
    cleanup that turns Refined into Compatible is a further operation. -/
theorem initial {K : Set X} {F q : ℕ} (D : Domain K)
    (Q : Grid K F q) (diag : Fin F → Bool) :
    ∃ T : ℕ, ∃ t : Refined Q diag T, Q.Rational → t.Rational := by
  obtain ⟨P⟩ := CutGrid.make Q diag
  exact P.enumerate D

#print axioms initial
end PolyHex.Prescribed
