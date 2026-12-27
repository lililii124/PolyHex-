import PanelMesh
import HexFilling
import SolidFrontier
import PanelRational
import BeltRational

/-!
# A reflection filling with its exact geometric boundary

No rationality of a support equation is needed. The height can be
decreased independently of the prescribed boundary, and the endpoints
of every rim edge occur on an upper panel.
-/
namespace PolyHex.Reflection.Panels
open Set Cubical Prescribed
noncomputable section
variable {ι κ τ : Type} {P : Supports ι} (D : Panels P κ τ)

def adjusted : Panels P.rationalize κ τ where
  g := D.g
  edge := D.edge
  bounds := D.bounds
  upper_cover := D.upper_cover
  rim_cover := D.rim_cover
  unique := D.unique
  edge_unique := D.edge_unique
  ne := D.ne
  meet := D.meet
  along := D.along

theorem hex_rational (height : Rational.Scalar P.η)
    (rat : ∀ i u, RationalPoint ((D.g i).v u)) (s u) :
    RationalPoint ((D.hex s).cell.corner u) := by
  rcases s with ⟨m,b,i⟩|j
  · exact sideSolid_rational P (D.g i) (D.wall i) (D.equation i) (D.patch_up i)
      height (rat i) m b u
  · exact beltHex_rational P (rim_independent P (D.edge_sub j) (D.ne j)) height
      (D.edge_coords rat j).1 (D.edge_coords rat j).2 u

variable [Fintype ι] [Nonempty ι]

def fill : HexFilling (flat '' solid P) (Slot κ τ) :=
  ⟨D.hex,D.mesh.cover,D.mesh.meet,D.regular.distinct⟩

omit [Nonempty ι] in
theorem skin (x) : x ∈ frontier (flat '' solid P) ↔ ∃ t : Bool × κ, x ∈ D.panel t.1 t.2 := by
  rw [solid_frontier,image_union,← D.upper_cover,image_iUnion,image_iUnion,image_iUnion]
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro (⟨i,h⟩|⟨i,h⟩)
    · refine ⟨(false,i),?_⟩
      rw [panel_image]
      exact h
    · refine ⟨(true,i),?_⟩
      rw [panel_image]
      exact h
  · rintro ⟨⟨m,i⟩,h⟩
    rw [panel_image] at h
    cases m
    · exact Or.inl ⟨i,h⟩
    · exact Or.inr ⟨i,h⟩

theorem panel_injective : Function.Injective (fun t : Bool × κ => D.panel t.1 t.2) := by
  rintro ⟨m,i⟩ ⟨k,l⟩ eq
  have bd : D.panel m i ⊆ frontier (flat '' solid P) :=
    fun x hx => (D.skin x).mpr ⟨(m,i),hx⟩
  have e := D.fill.outer_unique (i:=.inl (m,false,i)) (j:=.inl (k,false,l))
    (D.cap m i) bd (eq.subset.trans (D.cap k l).1.2.2.2.1)
  exact congrArg (fun s : Bool × Bool × κ => (s.1,s.2.2)) (Sum.inl.inj e)

theorem exact_skin (S) : (D.fill.HasFacet S ∧ S ⊆ frontier (flat '' solid P)) ↔
    ∃ t : Bool × κ, S = D.panel t.1 t.2 :=
  D.fill.exact_boundary (S:=fun t : Bool × κ => D.panel t.1 t.2)
    (fun t => ⟨.inl (t.1,false,t.2),D.cap t.1 t.2⟩) D.skin S

theorem fill_rational (height : Rational.Scalar P.η)
    (rat : ∀ i u, RationalPoint ((D.g i).v u)) : D.fill.Rational :=
  D.hex_rational height rat

def rationalFill : HexFilling (flat '' solid P) (Slot κ τ) := D.adjusted.fill

theorem rationalFill_rat (rat : ∀ i u, RationalPoint ((D.g i).v u)) :
    D.rationalFill.Rational :=
  D.adjusted.fill_rational P.rationalize_eta rat

theorem reflection_filling [Finite κ] [Finite τ] :
    let f := Nat.card (Bool × κ)
    let b := Nat.card τ
    ∃ L : HexFilling (flat '' solid P) (Fin (2*f+b)),
      (∀ S, (L.HasFacet S ∧ S ⊆ frontier (flat '' solid P)) ↔
        ∃ t : Bool × κ, S = D.panel t.1 t.2) ∧
      ((∀ i u, RationalPoint ((D.g i).v u)) → L.Rational) := by
  let e := (Finite.equivFinOfCardEq (slot_card (κ:=κ) (τ:=τ))).symm
  refine ⟨D.rationalFill.reindex e,fun S => ?_,fun h =>
    (D.rationalFill.reindex_rat e).mpr (D.rationalFill_rat h)⟩
  rw [HexFilling.reindex_facet]
  exact D.adjusted.exact_skin S

#print axioms adjusted
#print axioms hex_rational
#print axioms fill
#print axioms skin
#print axioms panel_injective
#print axioms exact_skin
#print axioms fill_rational
#print axioms rationalFill_rat
#print axioms reflection_filling
end
end PolyHex.Reflection.Panels
