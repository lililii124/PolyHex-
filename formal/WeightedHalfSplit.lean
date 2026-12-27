import LocalSplit
import FillingAssembly
import Rational

/-!
# Gluing the children of a stellar tetrahedron split

Each pair of distinct children meets in the whole triangle obtained by
dropping the other child's missing slot. Only the closed facets covering
that triangle have to be matched. There is no condition on a choice of
a top cell through an edge or a vertex of the triangle.
-/
namespace PolyHex.LocalSplit
open Set Prescribed StellarMap
open Cubical (X)
noncomputable section

section Common
variable {K B : Set X} {I J : Type} (L : HexFilling K I) (N : HexFilling B J)

/-- A common closed facet through every point of the specified set. -/
def Common (E : Set X) : Prop :=
  ∀ x ∈ E, ∃ S, x ∈ S ∧ L.HasFacet S ∧ N.HasFacet S

variable {L N} {E G : Set X}

theorem Common.symm (h : Common L N E) : Common N L E := by
  intro x hx
  obtain ⟨S,hs,a,b⟩ := h x hx
  exact ⟨S,hs,b,a⟩

theorem Common.of_cover {α : Type} {A : α → Set X}
    (cover : (⋃ k, A k) = E) (left : ∀ k, L.HasFacet (A k)) (right : ∀ k, N.HasFacet (A k)) :
    Common L N E := by
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (cover.symm.subset hx)
  exact ⟨_,hk,left k,right k⟩

theorem Common.union {α : Type} {A : α → Set X}
    (cover : (⋃ k, A k) = E) (h : ∀ k, Common L N (A k)) : Common L N E := by
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp (cover.symm.subset hx)
  exact h k x hk

theorem Common.mono (h : Common L N E) (sub : G ⊆ E) : Common L N G :=
  fun x hx => h x (sub hx)
end Common

namespace Layout
variable {I : Type} {J : I → Type} {v : Tet} {a : Coeff} (D : Layout I)
    (hv : AffineIndependent ℝ v) (ha : a ∈ stdSimplex ℝ (Fin 4))
    (active : ∀ k, 0 < a k ↔ ∃ r, D.drop r = k)

include active in
theorem positive (r) : 0 < a (D.drop r) := (active _).mpr ⟨r,rfl⟩

include ha active in
theorem coverage (v : Tet) (x : X) :
    x ∈ hull v ↔ ∃ r, x ∈ hull (D.tet v a r) := by
  rw [← D.covers v ha active,mem_iUnion]

include hv ha active in
theorem interior_private (i) (x) (hx : x ∈ interior (hull (D.tet v a i)))
    (j) (hit : x ∈ hull (D.tet v a j)) : j = i := by
  have pi := D.positive active i
  have pj := D.positive active j
  rw [D.body v ha i pi] at hx
  rw [D.body v ha j pj] at hit
  have ex := (shared_face hv pi pj).2.1
  have eq := FacetGeometry.extreme_interior ex hx ⟨interior_subset hx,hit⟩
  by_contra ne
  exact (shared_proper hv pi (fun e => ne (D.distinct i j e).symm)).2 eq.symm.subset

include hv ha active in
theorem shared {i j} (ne : i ≠ j) :
    hull (D.tet v a i) ∩ hull (D.tet v a j) =
      oldFace (replaced v a (D.drop i)) (D.drop j) := by
  have pi := D.positive active i
  have pj := D.positive active j
  rw [D.body v ha i pi,D.body v ha j pj]
  exact shared_vertices hv ha pi pj (fun e => ne (D.distinct i j e))

theorem tet_rat (rv : ∀ i, RationalPoint (v i)) (ra : Rational.Coords a) (r k) :
    RationalPoint (D.tet v a r k) := by
  unfold tet replaced
  simp only [Function.comp_apply]
  split
  · exact Rational.eval_point rv ra
  · exact rv _

variable (L : ∀ i, HexFilling (hull (D.tet v a i)) (J i))
    (overlap : ∀ i j, i ≠ j → Common (L i) (L j)
      (hull (D.tet v a i) ∩ hull (D.tet v a j)))

include overlap in
theorem agree : HexFilling.Agree L := by
  intro i j ne x hi hj
  obtain ⟨S,hs,l,r⟩ := overlap i j ne x ⟨hi,hj⟩
  exact ⟨S,hs,(L i).face_of_facet l,(L j).face_of_facet r⟩

def join : HexFilling (hull v) (Σ i, J i) :=
  HexFilling.join L (D.coverage ha active v) (D.interior_private hv ha active)
    (D.agree L overlap)

theorem join_facet {S} : (D.join hv ha active L overlap).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  HexFilling.join_facet L _ _ _

theorem join_face {S} : (D.join hv ha active L overlap).HasFace S ↔ ∃ i, (L i).HasFace S :=
  HexFilling.join_face L _ _ _

theorem join_rat : (D.join hv ha active L overlap).Rational ↔ ∀ i, (L i).Rational :=
  HexFilling.join_rat L _ _ _

end Layout

theorem total_card {I : Type} [Fintype I] (J : I → Type) [∀ i, Finite (J i)] :
    Nat.card (Σ i, J i) = ∑ i, Nat.card (J i) := by
  letI := fun i => Fintype.ofFinite (J i)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma]

theorem three_card (J : Fin 3 → Type) [∀ i, Finite (J i)] :
    Nat.card (Σ i, J i) = Nat.card (J 0) + Nat.card (J 1) + Nat.card (J 2) := by
  rw [total_card,Fin.sum_univ_three]

theorem four_card (J : Fin 4 → Type) [∀ i, Finite (J i)] :
    Nat.card (Σ i, J i) = Nat.card (J 0) + Nat.card (J 1) + Nat.card (J 2) + Nat.card (J 3) := by
  rw [total_card,Fin.sum_univ_four]

theorem active22 {a : Coeff} (ha : Inside a) (k : Fin 4) : 0 < a k ↔ ∃ r, two.drop r = k :=
  ⟨fun _ => (by decide : ∀ k, ∃ r, two.drop r = k) k,fun _ => ha.positive k⟩

#print axioms Common.symm
#print axioms Common.of_cover
#print axioms Common.union
#print axioms Common.mono
#print axioms Layout.positive
#print axioms Layout.coverage
#print axioms Layout.interior_private
#print axioms Layout.shared
#print axioms Layout.tet_rat
#print axioms Layout.agree
#print axioms Layout.join
#print axioms Layout.join_facet
#print axioms Layout.join_face
#print axioms Layout.join_rat
#print axioms total_card
#print axioms three_card
#print axioms four_card
#print axioms active22
end
end PolyHex.LocalSplit
