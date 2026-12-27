import HexFilling

/-!
# Combining indexed local fillings without altering their geometry

Every point common to two regions must lie in a common closed face of
their refinements. This allows lower dimensional contacts and partial
contacts with an unrefined region.
-/
namespace PolyHex.Prescribed.HexFilling
open Set Cubical
noncomputable section

variable {K : Set X} {I : Type} {J : I → Type} {P : I → Set X}
  (L : ∀ i, HexFilling (P i) (J i))

def Agree : Prop :=
  ∀ i j, i ≠ j → ∀ x, x ∈ P i → x ∈ P j →
    ∃ E, x ∈ E ∧ (L i).HasFace E ∧ (L j).HasFace E

variable (cov : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i)
  (priv : ∀ i x, x ∈ interior (P i) → ∀ j, x ∈ P j → j = i)
  (glue : Agree L)

def join : HexFilling K (Σ i, J i) where
  block a := (L a.1).block a.2
  cover := (assemble_cubical (fun i => (L i).mesh) glue cov).cover
  meet := (assemble_cubical (fun i => (L i).mesh) glue cov).meet
  distinct := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    change (L i).body a = (L j).body b at h
    obtain ⟨x,hx⟩ := ((L i).block a).full
    have e := priv i x (interior_mono ((L i).subset a) hx) j
      ((L j).subset b (h.subset (interior_subset hx)))
    subst j
    have f := (L i).distinct h
    subst b
    rfl

theorem join_face {E} : (join L cov priv glue).HasFace E ↔ ∃ i, (L i).HasFace E := by
  constructor
  · rintro ⟨⟨i,a⟩,h⟩
    exact ⟨i,a,h⟩
  · rintro ⟨i,a,h⟩
    exact ⟨⟨i,a⟩,h⟩

theorem join_facet {E} : (join L cov priv glue).HasFacet E ↔ ∃ i, (L i).HasFacet E := by
  constructor
  · rintro ⟨⟨i,a⟩,h⟩
    exact ⟨i,a,h⟩
  · rintro ⟨i,a,h⟩
    exact ⟨⟨i,a⟩,h⟩

theorem join_rat : (join L cov priv glue).Rational ↔ ∀ i, (L i).Rational :=
  ⟨fun h i a => h ⟨i,a⟩,fun h a => h a.1 a.2⟩

variable [∀ i, Finite (J i)] {F q k : ℕ} {Q : Grid K F q}
  (base : ∀ f, ∃ i, (L i).HasFace (Q.quad f).body)
  (bound : ∀ i, Nat.card (J i) ≤ k)

def number (i) := (L i).reindex (Finite.equivFin (J i)).symm

theorem number_face (i) (S) : (number L i).HasFace S ↔ (L i).HasFace S :=
  (L i).reindex_face _ _

theorem number_rat (i) : (number L i).Rational ↔ (L i).Rational :=
  (L i).reindex_rat _

def refineRegions : RegionRefinement Q P k where
  size i := Nat.card (J i)
  part i := (number L i).mesh
  regular i := (number L i).regular
  sides i a := ((number L i).block a.1).face a.2
  labels i := ⟨fun a => ((number L i).block a).distinct,
    fun a => ((number L i).block a).listed⟩
  interfaces := by
    intro i j ne x hx hy
    obtain ⟨E,hE,a,b⟩ := glue i j ne x hx hy
    exact ⟨E,hE,(number_face L i E).mpr a,(number_face L j E).mpr b⟩
  base := by
    intro f
    obtain ⟨i,hi⟩ := base f
    obtain ⟨a,ha⟩ := (number_face L i _).mpr hi
    exact ⟨i,a,ha.extreme⟩
  bound := bound

theorem refineRegions_rat : (refineRegions L glue base bound).Rational ↔
    ∀ i, (L i).Rational :=
  ⟨fun h i => (number_rat L i).mp (h i),fun h i => (number_rat L i).mpr (h i)⟩

#print axioms join
#print axioms join_face
#print axioms join_facet
#print axioms join_rat
#print axioms number
#print axioms number_face
#print axioms number_rat
#print axioms refineRegions
#print axioms refineRegions_rat
end
end PolyHex.Prescribed.HexFilling
