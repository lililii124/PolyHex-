import BoundaryPolyhedral
import CycleTheorem

/-!
# Mesh and parity conditions without labels

All geometric cells are sets of points. The set of prescribed quads
and the set of all hexahedra are finite sets. Their cardinalities
are preserved exactly on passing to and from a numbered mesh.
-/
namespace PolyHex.Prescribed.Unnumbered
open Cubical Set BoundaryQuads

def Edge (B : Finset Tuple) (e : Set X) : Prop :=
  ∃ v ∈ B, ∃ j : Fin 4, e = {v j,v (j+1)}

def Cycles (K : Set X) (B : Finset Tuple) : Prop :=
  B.card % 2 = 0 ∧ ∀ E : Finset (Set X), (∀ e ∈ E, Edge B e) →
    Unordered.EvenDegrees E → Unordered.Bounds K E → E.card % 2 = 0

def RationalSurface (B : Finset Tuple) : Prop := ∀ v ∈ B, ∀ j, RationalPoint (v j)

structure Mesh (K : Set X) (B : Finset Tuple) (C : Finset (Set X)) : Prop where
  compact : ∀ A ∈ C, IsCompact A
  convex : ∀ A ∈ C, Convex ℝ A
  cube : ∀ A ∈ C, Nonempty (FacePoset A ≃o FacePoset CubeExample.cube)
  cover : ∀ x, x ∈ K ↔ ∃ A ∈ C, x ∈ A
  meet : ∀ A ∈ C, ∀ D ∈ C, IsExtreme ℝ A (A ∩ D)
  skin : ∀ S, ((∃ A ∈ C, Facet A S) ∧ S ⊆ frontier K) ↔ ∃ v ∈ B, S = body v

def RationalMesh (C : Finset (Set X)) : Prop :=
  ∀ A ∈ C, ∀ x ∈ A.extremePoints ℝ, RationalPoint x

variable {K : Set X} {B : Finset Tuple} {C : Finset (Set X)}
  {F q H : ℕ} {Q : Grid K F q}

namespace Lists
variable (h : Lists Q B)
include h

theorem all (i) : (Q.quad i).v ∈ B := (h _).mpr ⟨i,rfl⟩

theorem card : B.card = F := by
  let f : Fin F ↪ Tuple := ⟨_,Lists.injective Q⟩
  have eq : B = Finset.univ.map f := by
    ext v
    rw [h v,Finset.mem_map]
    exact ⟨fun ⟨i,eq⟩ => ⟨i,Finset.mem_univ _,eq⟩,fun ⟨i,_,eq⟩ => ⟨i,eq⟩⟩
  rw [eq,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem edges (e) : Edge B e ↔ e ∈ Q.unorderedEdges := by
  rw [Q.mem_unorderedEdges]
  constructor
  · rintro ⟨v,hv,j,he⟩
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact ⟨i,j,he⟩
  · rintro ⟨i,j,he⟩
    exact ⟨_,h.all i,j,he⟩

theorem cycles : Cycles K B ↔ Q.CycleConditions := by
  simp only [Cycles,h.card,h.edges,Grid.CycleConditions]
  rfl

theorem rational : RationalSurface B ↔ Q.Rational := by
  constructor
  · exact fun rat i => rat _ (h.all i)
  · intro rat v hv
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact rat i

theorem match_face (S) : (∃ v ∈ B, S = body v) ↔ ∃ i, S = (Q.quad i).body := by
  constructor
  · rintro ⟨v,hv,he⟩
    obtain ⟨i,rfl⟩ := (h v).mp hv
    exact ⟨i,he⟩
  · rintro ⟨i,he⟩
    exact ⟨_,h.all i,he⟩

theorem index (m : Mesh K B C) :
    ∃ L : LatticeMesh Q C.card, (L.Rational ↔ RationalMesh C) ∧
      ∀ A, A ∈ C ↔ ∃ i, L.body i = A := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  let A := fun i => (e i).val
  have mem (i) : A i ∈ C := (e i).property
  have onto (D) : D ∈ C ↔ ∃ i, A i = D := by
    constructor
    · intro hd
      exact ⟨e.symm ⟨D,hd⟩,by unfold A; rw [e.apply_symm_apply]⟩
    · rintro ⟨i,rfl⟩
      exact mem i
  let L : LatticeMesh Q C.card := {
    body := A
    compact := fun i => m.compact _ (mem i)
    convex := fun i => m.convex _ (mem i)
    cube := fun i => m.cube _ (mem i)
    distinct := Subtype.val_injective.comp e.injective
    cover := by
      intro x
      rw [m.cover]
      constructor
      · rintro ⟨D,hd,hx⟩
        obtain ⟨i,rfl⟩ := (onto _).mp hd
        exact ⟨i,hx⟩
      · rintro ⟨i,hx⟩
        exact ⟨_,mem i,hx⟩
    meet := fun i j => ⟨m.meet _ (mem i) _ (mem j),
      by rw [inter_comm]; exact m.meet _ (mem j) _ (mem i)⟩
    skin := by
      intro S
      rw [← h.match_face,← m.skin]
      refine and_congr_left' ?_
      constructor
      · rintro ⟨i,hf⟩
        exact ⟨_,mem i,hf⟩
      · rintro ⟨D,hd,hf⟩
        obtain ⟨i,rfl⟩ := (onto _).mp hd
        exact ⟨i,hf⟩ }
  refine ⟨L,⟨?_,fun rat i => rat _ (mem i)⟩,onto⟩
  intro rat D hd
  obtain ⟨i,rfl⟩ := (onto _).mp hd
  exact rat i

theorem erase (L : LatticeMesh Q H) :
    ∃ C, Mesh K B C ∧ C.card = H ∧ (RationalMesh C ↔ L.Rational) ∧
      ∀ A, A ∈ C ↔ ∃ i, L.body i = A := by
  let C := Finset.univ.map (⟨L.body,L.distinct⟩ : Fin H ↪ Set X)
  have onto (A) : A ∈ C ↔ ∃ i, L.body i = A := by
    rw [show C = _ from rfl,Finset.mem_map]
    exact ⟨fun ⟨i,_,e⟩ => ⟨i,e⟩,fun ⟨i,e⟩ => ⟨i,Finset.mem_univ _,e⟩⟩
  have mem (i) : L.body i ∈ C := (onto _).mpr ⟨i,rfl⟩
  have all {p : Set X → Prop} (u : ∀ i, p (L.body i)) : ∀ A ∈ C, p A := by
    intro A ha
    obtain ⟨i,rfl⟩ := (onto _).mp ha
    exact u i
  refine ⟨C,⟨all L.compact,all L.convex,all L.cube,?_,?_,?_⟩,?_,⟨fun r i => r _ (mem i),
    fun r => all r⟩,onto⟩
  · intro x
    rw [L.cover]
    constructor
    · rintro ⟨i,hx⟩
      exact ⟨_,mem i,hx⟩
    · rintro ⟨A,ha,hx⟩
      obtain ⟨i,rfl⟩ := (onto _).mp ha
      exact ⟨i,hx⟩
  · exact all fun i => all fun j => (L.meet i j).1
  · intro S
    rw [h.match_face,← L.skin]
    refine and_congr_left' ?_
    constructor
    · rintro ⟨A,ha,hf⟩
      obtain ⟨i,rfl⟩ := (onto _).mp ha
      exact ⟨i,hf⟩
    · rintro ⟨i,hf⟩
      exact ⟨_,mem i,hf⟩
  · rw [show C = _ from rfl,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem exists_mesh : (∃ C, Mesh K B C) ↔ ∃ H, Nonempty (LatticeMesh Q H) := by
  constructor
  · rintro ⟨C,m⟩
    obtain ⟨L,_⟩ := h.index m
    exact ⟨_,⟨L⟩⟩
  · rintro ⟨_,⟨L⟩⟩
    obtain ⟨C,m,_⟩ := h.erase L
    exact ⟨C,m⟩

#print axioms all
#print axioms card
#print axioms edges
#print axioms cycles
#print axioms rational
#print axioms match_face
#print axioms index
#print axioms erase
#print axioms exists_mesh
end Lists

#print axioms Edge
#print axioms Cycles
#print axioms RationalSurface
#print axioms Mesh
#print axioms RationalMesh
end PolyHex.Prescribed.Unnumbered
