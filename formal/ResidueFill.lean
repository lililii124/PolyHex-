import TetAgreement
import WeightedHalfFit
import PhysicalColors
import ReferenceRational

/-!
# A convex hexahedral filling of the entire tetrahedral remainder

Only vertex data in physical space are shared. The original singular
marking may have nontrivial holonomy and the vertex correction is
arbitrary. The bound counts actual cells, including all local splits.
-/
namespace PolyHex.TetCover
open Set Cubical Prescribed TileRule
variable {m : ℕ} {R : Set X} (C : TetCover m R)

def Shows (w : Weight) (Z : TileRule.Relation) {I : Type} (L : HexFilling R I) : Prop :=
  ∀ t : Fin 3 → X, AffineIndependent ℝ t → (∃ i, range t ⊆ range (C.v i)) →
    ¬ Z (t 0) (t 1) → Z (t 1) (t 2) → Mixed w L (t 0) (t 1) (t 2)

theorem fill_all (w : Weight) (Z : TileRule.Relation)
    (colors : ∀ i, ∃ c, Labels Z (C.v i) c) :
    ∃ n ≤ m*774, ∃ L : HexFilling R (Fin n), C.Shows w Z L ∧ (C.Rational → Rat w → L.Rational) := by
  choose c lab using colors
  choose size bound L fit rat using fun i => TileRule.fill (C.rank i) w (c i)
  have ready : ∀ i, Ready w Z (L i) (C.v i) := fun i => ⟨c i,lab i,fit i⟩
  let J := Σ i, Fin (size i)
  let e := (Finite.equivFin J).symm
  have size_bound : Nat.card J ≤ m*774 := by
    rw [Nat.card_eq_fintype_card]
    have limit := Assembly.uniform_bound (I:=Fin m) (J:=fun i => Fin (size i)) 774
      (fun i => by rw [Fintype.card_fin]; exact bound i)
    rw [Fintype.card_fin] at limit
    exact limit
  let G := C.refined L ready
  refine ⟨_,size_bound,G.reindex e,?_,?_⟩
  · intro t ht hit a b
    exact LocalSplit.carried_mono (C.refined_mixed L ready t ht hit a b)
      (fun S h => (G.reindex_facet e S).mpr h)
  · intro rv rw
    exact (G.reindex_rat e).mpr ((C.refined_rational L ready).mpr
      (fun i => rat i (rv i) rw))

theorem fill_marked {K : Set X} {F q : ℕ} {Q : Grid K F q}
    (sub : R ⊆ K) (w : Weight) (E : Marking Q) (corr : X → Bool) :
    ∃ n ≤ m*774, ∃ L : HexFilling R (Fin n), C.Shows w (E.zero corr) L ∧
      (C.Rational → Rat w → L.Rational) :=
  C.fill_all w (E.zero corr)
    (fun i => E.zero_tet corr (C.v i) ((C.subset i).trans sub))

#print axioms Shows
#print axioms fill_all
#print axioms fill_marked
end PolyHex.TetCover
