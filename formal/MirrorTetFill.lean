import MirrorTetPanels
import MirrorTetMap
import FillingMap

/-!
# Projective placement of the 86 cells

An upper boundary of 20 panels with the specified three rim cuts
induces 40 panels on the full boundary. The same chart transports
every cell and every boundary panel into the target tetrahedron.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

variable {J : Fin 3 → Type} (D : ∀ k, QuadNet (Tri (face k)) (J k))
  (cut : Fin 3 → X)
  (inside : ∀ k, cut k ∈ openSegment ℝ (tip k false) (tip k true))
  (side : ∀ k b, (D k).Edge u (tip k b))
  (trace : ∀ k b, (D k).Edge (tip k b) (cut k))
  (total : Nat.card (Σ k, J k) = 20)
  (p : Fin 4 → X) (hp : AffineIndependent ℝ p)
  (w : Fin 4 → ℝ) (hw : ∀ k, 0 < w k)

def imagePanel (b : Bool) (k : Fin 3) (a : J k) : Set X :=
  Projection.F (chart p hp w hw).toLinearMap '' display D b k a

include cut inside side trace in
theorem image_skin (x : X) :
    x ∈ frontier (Tet p) ↔ ∃ b k a, x ∈ imagePanel D p hp w hw b k a := by
  have co : IsCompact (flat '' solid P) := by
    rw [solid_eq]
    exact (finite_range _).isCompact_convexHull
  have eq := Projection.image_frontier (chart p hp w hw) (chart_positive p hp w hw) co
  rw [chart_image] at eq
  rw [← eq]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨b,k,a,h⟩ := (display_skin D cut inside side trace y).mp hy
    exact ⟨b,k,a,y,h,rfl⟩
  · rintro ⟨b,k,a,y,hy,rfl⟩
    exact ⟨y,(display_skin D cut inside side trace y).mpr ⟨b,k,a,hy⟩,rfl⟩

def numbering : Fin 86 ≃ Slot (Σ k, J k) (Fin 3 × Bool) :=
  letI := Nat.finite_of_card_ne_zero (show Nat.card (Σ k, J k) ≠ 0 by omega)
  (Finite.equivFinOfCardEq (cell_count total)).symm

def fill86 : HexFilling (Tet p) (Fin 86) :=
  (((panels D cut inside side trace).fill.reindex (numbering total)).map
    (chart p hp w hw) (chart_positive p hp w hw) (chart_image p hp w hw))

theorem fill86_facet (b : Bool) (k : Fin 3) (a : J k) :
    (fill86 D cut inside side trace total p hp w hw).HasFacet (imagePanel D p hp w hw b k a) := by
  let A := panels D cut inside side trace
  have f : A.fill.HasFacet (display D b k a) :=
    ⟨.inl (b,false,⟨k,a⟩),A.cap b ⟨k,a⟩⟩
  exact (A.fill.reindex (numbering total)).map_facet
    (chart p hp w hw) (chart_positive p hp w hw) (chart_image p hp w hw)
    ((A.fill.reindex_facet (numbering total) _).mpr f)

theorem fill86_exact (S : Set X) :
    ((fill86 D cut inside side trace total p hp w hw).HasFacet S ∧ S ⊆ frontier (Tet p)) ↔
      ∃ b k a, S = imagePanel D p hp w hw b k a := by
  let E := fill86 D cut inside side trace total p hp w hw
  let G := fun t : Bool × (Σ k, J k) => imagePanel D p hp w hw t.1 t.2.1 t.2.2
  have g (t) : E.HasFacet (G t) :=
    fill86_facet D cut inside side trace total p hp w hw t.1 t.2.1 t.2.2
  have skin (x) : x ∈ frontier (Tet p) ↔ ∃ t, x ∈ G t := by
    rw [image_skin D cut inside side trace p hp w hw]
    exact ⟨fun ⟨b,k,a,h⟩ => ⟨⟨b,k,a⟩,h⟩,fun ⟨⟨b,k,a⟩,h⟩ => ⟨b,k,a,h⟩⟩
  refine (E.exact_boundary g skin S).trans ?_
  exact ⟨fun ⟨⟨b,k,a⟩,h⟩ => ⟨b,k,a,h⟩,fun ⟨b,k,a,h⟩ => ⟨⟨b,k,a⟩,h⟩⟩

theorem fill86_rational (rd : ∀ k, (D k).Rational)
    (rp : ∀ k, RationalPoint (p k)) (rw : Rational.Coords w) :
    (fill86 D cut inside side trace total p hp w hw).Rational := by
  let A := panels D cut inside side trace
  have rf : A.fill.Rational :=
    A.fill_rational height_rational ((panels_rational D cut inside side trace).mpr rd)
  exact (A.fill.reindex (numbering total)).map_rat
    (chart p hp w hw) (chart_positive p hp w hw) (chart_image p hp w hw)
    ((A.fill.reindex_rat (numbering total)).mpr rf) (chart_rational p hp w hw rp rw).1

#print axioms imagePanel
#print axioms image_skin
#print axioms numbering
#print axioms fill86
#print axioms fill86_facet
#print axioms fill86_exact
#print axioms fill86_rational
end
end PolyHex.MirrorTet
