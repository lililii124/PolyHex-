import BoundaryQuadGrid
import BoundaryStart
import CenterSplit
import Residue

/-!
# Domains and unnumbered quadrangulations

A connected manifold presented as a finite union of full tetrahedra
already has compact regular closed support. No conformity or compatibility
with the quads is needed in this presentation. In the reverse direction
the fixed-boundary construction supplies such a presentation.
-/
namespace PolyHex.Prescribed
open Set Cubical BoundaryQuads

namespace Unnumbered

abbrev Tuple := Fin 4 → X

def Polyhedral (K : Set X) : Prop :=
  IsConnected K ∧ Manifold K ∧
    ∃ C : Finset Tuple, (∀ w ∈ C, AffineIndependent ℝ w) ∧
      ∀ x, x ∈ K ↔ ∃ w ∈ C, x ∈ Tet w

structure Surface (K : Set X) (B : Finset Tuple) : Prop where
  strict : ∀ v ∈ B, StrictPlanar v
  meet : ∀ v ∈ B, ∀ w ∈ B, v ≠ w → Contact v (body v ∩ body w)
  twice : ∀ E, (∃ v ∈ B, ∃ j, side v j = E) →
    ∃ v ∈ B, ∃ w ∈ B, v ≠ w ∧ ∀ z ∈ B, (∃ j, side z j = E) ↔ z = v ∨ z = w
  skin : ∀ x, x ∈ frontier K ↔ ∃ v ∈ B, x ∈ body v

variable {K : Set X} {B : Finset Tuple} {F q : ℕ}

theorem Polyhedral.domain (d : Polyhedral K) : Domain K := by
  obtain ⟨conn,man,C,full,cover⟩ := d
  have eq : K = ⋃ t : C, Tet t.val := by
    ext x
    rw [cover,mem_iUnion]
    exact ⟨fun ⟨w,h,hx⟩ => ⟨⟨w,h⟩,hx⟩,fun ⟨w,hx⟩ => ⟨w.val,w.property,hx⟩⟩
  have compact (t : C) : IsCompact (Tet t.val) := (finite_range _).isCompact_convexHull
  refine ⟨eq.symm ▸ isCompact_iUnion compact,conn,?_,man⟩
  rw [eq]
  exact Residue.regular_union _ (fun t => (compact t).isClosed)
    (fun _ => convex_convexHull ℝ _) (fun t => ⟨_,CenterSplit.center_mem (full _ t.property)⟩)

theorem domain_iff (Q : Grid K F q) : Domain K ↔ Polyhedral K := by
  classical
  refine ⟨?_,Polyhedral.domain⟩
  intro d
  obtain ⟨_,t,_⟩ := fixed_boundary d Q (fun _ => false)
  refine ⟨d.connected,d.manifold,Finset.univ.image t.vertices,?_,?_⟩
  · intro w hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
    exact t.independent i
  · intro x
    rw [t.cover]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),hx⟩
    · rintro ⟨w,hw,hx⟩
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hw
      exact ⟨i,hx⟩

def Lists (Q : Grid K F q) (B : Finset Tuple) : Prop :=
  ∀ v, v ∈ B ↔ ∃ i, (Q.quad i).v = v

theorem Surface.grid (h : Surface K B) :
    ∃ q, ∃ Q : Grid K B.card q, Lists Q B := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let V := fun i => (e i).val
  have onto (v) : v ∈ B ↔ ∃ i, V i = v := by
    constructor
    · intro hv
      exact ⟨e.symm ⟨v,hv⟩,by unfold V; rw [e.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact (e i).property
  have inj : Function.Injective V := Subtype.val_injective.comp e.injective
  have faces : BoundaryFaces K V := by
    refine ⟨fun i => h.strict _ (e i).property,
      fun i j ne => h.meet _ (e i).property _ (e j).property (inj.ne ne),?_,?_⟩
    · rintro E ⟨a,j,he⟩
      obtain ⟨v,hv,w,hw,ne,use⟩ := h.twice E ⟨_,(e a).property,j,he⟩
      obtain ⟨f,rfl⟩ := (onto v).mp hv
      obtain ⟨g,rfl⟩ := (onto w).mp hw
      refine ⟨f,g,fun eq => ne (congrArg V eq),?_⟩
      intro k
      exact (use _ (e k).property).trans (or_congr inj.eq_iff inj.eq_iff)
    · intro x
      rw [h.skin]
      constructor
      · rintro ⟨v,hv,hx⟩
        obtain ⟨i,rfl⟩ := (onto v).mp hv
        exact ⟨i,hx⟩
      · rintro ⟨i,hx⟩
        exact ⟨_,(e i).property,hx⟩
  obtain ⟨q,Q,same⟩ := (boundaryFaces_iff K V).mp faces
  exact ⟨q,Q,by rw [← same] at onto; exact onto⟩

theorem Lists.injective (Q : Grid K F q) : Function.Injective (fun i => (Q.quad i).v) :=
  fun _ _ h => Q.unique (congrArg body h)

theorem Lists.surface {Q : Grid K F q} (h : Lists Q B) : Surface K B := by
  have faces := Q.boundaryFaces
  have mem (i) := (h ((Q.quad i).v)).mpr ⟨i,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact faces.strict i
  · intro v hv w hw ne
    obtain ⟨i,rfl⟩ := (h v).mp hv
    obtain ⟨j,rfl⟩ := (h w).mp hw
    exact faces.meet i j (fun eq => ne (congrArg (fun i => (Q.quad i).v) eq))
  · rintro E ⟨v,hv,j,he⟩
    obtain ⟨a,rfl⟩ := (h v).mp hv
    obtain ⟨i,k,ne,use⟩ := faces.twice E ⟨a,j,he⟩
    refine ⟨_,mem i,_,mem k,(Lists.injective Q).ne ne,?_⟩
    intro v hv
    obtain ⟨l,rfl⟩ := (h v).mp hv
    exact (use l).trans (or_congr (Lists.injective Q).eq_iff.symm (Lists.injective Q).eq_iff.symm)
  · intro x
    rw [faces.skin]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨_,mem i,hx⟩
    · rintro ⟨v,hv,hx⟩
      obtain ⟨i,rfl⟩ := (h v).mp hv
      exact ⟨i,hx⟩

theorem surface_iff (K : Set X) (B : Finset Tuple) :
    Surface K B ↔ ∃ q, ∃ Q : Grid K B.card q, Lists Q B :=
  ⟨Surface.grid,fun ⟨_,_,h⟩ => h.surface⟩

#print axioms Polyhedral
#print axioms Surface
#print axioms Polyhedral.domain
#print axioms domain_iff
#print axioms Lists
#print axioms Surface.grid
#print axioms Lists.injective
#print axioms Lists.surface
#print axioms surface_iff
end Unnumbered
end PolyHex.Prescribed
