import PieceSkin

/-!
# The three children over a prescribed face center

The two descriptions of an internal triangle agree on its singleton,
its ordered zero edge and all three weights. They therefore produce
the same closed quadrilateral facets. No interface data are assumed.
-/
namespace PolyHex.LocalSplit
open Set StellarMap
open Prescribed (HexFilling Tri)
open Cubical (X)
open WeightedTriangle (Carried)
noncomputable section

variable {v : Tet} {a : Coeff} {p : DataR} {i j : Fin 3}

theorem tri_rotate (s x y : X) : Tri ![s,x,y] = convexHull ℝ {x,y,s} := by
  rw [branch_tri]
  apply congrArg (convexHull ℝ)
  ext z
  simp only [mem_insert_iff,mem_singleton_iff]
  tauto

theorem Prescribes.inner31 {K : Set X} {I : Type} {L : HexFilling K I}
    (h : Prescribes L (three.tet v a i) (allocation p i)) (k : Fin 2) :
    Carried L ![v (major i k).castSucc,v 3,evaluate v a]
      ![(interiorWeight p (major i k)).val,p.atB.e01.val,p.atD.e01.val] := by
  rw [slots] at h
  have f := h.2 k
  rw [endpoint_weight] at f
  fin_cases k <;> exact f

theorem Prescribes.outer31 {K : Set X} {I : Type} {L : HexFilling K I}
    (h : Prescribes L (three.tet v a i) (allocation p i)) :
    Carried L ![v 3,v (major i 0).castSucc,v (major i 1).castSucc]
      ![(pick p.atB i).val,(pick p.edges i).a.val,(pick p.edges i).b.val] ∧
    Carried L ![evaluate v a,v (major i 0).castSucc,v (major i 1).castSucc]
      ![(pick p.atD i).val,(pick p.edges i).a.val,(pick p.edges i).b.val] := by
  rw [slots] at h
  exact ⟨h.1 0,h.1 1⟩

variable {J : Fin 3 → Type} (hv : AffineIndependent ℝ v) (ha : FaceCenter a)
    (L : ∀ r, HexFilling (hull (three.tet v a r)) (J r))
    (skin : ∀ r, Prescribes (L r) (three.tet v a r) (allocation p r))

include hv ha skin in
theorem overlap31 (i j : Fin 3) (ne : i ≠ j) :
    Common (L i) (L j) (hull (three.tet v a i) ∩ hull (three.tet v a j)) := by
  obtain ⟨k,l,same⟩ := matching_slots i j ne
  have left := (skin i).inner31 k
  have right := (skin j).inner31 l
  rw [← same] at right
  rw [(shared_assignment hv ha p ne same).1,← tri_rotate]
  exact Common.carried left right

def join31 : HexFilling (hull v) (Σ r, J r) :=
  three.join hv ha.simplex (drop_active ha) L (overlap31 hv ha L skin)

theorem join31_facet {S} : (join31 hv ha L skin).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  three.join_facet hv ha.simplex (drop_active ha) L _

theorem join31_face {S} : (join31 hv ha L skin).HasFace S ↔ ∃ i, (L i).HasFace S :=
  three.join_face hv ha.simplex (drop_active ha) L _

theorem join31_rat : (join31 hv ha L skin).Rational ↔ ∀ i, (L i).Rational :=
  three.join_rat hv ha.simplex (drop_active ha) L _

theorem join31_skin : Skin31 (join31 hv ha L skin) v a p := by
  have inc (i) (S) (h : (L i).HasFacet S) : (join31 hv ha L skin).HasFacet S :=
    (join31_facet hv ha L skin).mpr ⟨i,h⟩
  exact ⟨fun i => carried_mono (skin i).outer31.1 (inc i),
    fun i => carried_mono (skin i).outer31.2 (inc i)⟩

theorem join31_card [∀ i, Finite (J i)] {n : ℕ} (size : ∀ i, Nat.card (J i) = n) :
    Nat.card (Σ i, J i) = 3 * n := by
  rw [three_card,size,size,size]
  omega

theorem join31_numbered {n : ℕ}
    (L : ∀ r, HexFilling (hull (three.tet v a r)) (Fin n))
    (skin : ∀ r, Prescribes (L r) (three.tet v a r) (allocation p r))
    (hv : AffineIndependent ℝ v) (ha : FaceCenter a) :
    ∃ H : HexFilling (hull v) (Fin (3*n)), Skin31 H v a p ∧
      (H.Rational ↔ ∀ i, (L i).Rational) ∧ (∀ S, H.HasFacet S ↔ ∃ i, (L i).HasFacet S) := by
  let e := (Finite.equivFinOfCardEq
    (join31_card (J:=fun _ => Fin n) (n:=n) (fun _ => by simp))).symm
  let M := join31 hv ha L skin
  refine ⟨M.reindex e, (join31_skin hv ha L skin).mono (fun S => (M.reindex_facet e S).mpr),
    (M.reindex_rat e).trans (join31_rat hv ha L skin),fun S => ?_⟩
  exact (M.reindex_facet e S).trans (join31_facet hv ha L skin)

#print axioms tri_rotate
#print axioms Prescribes.inner31
#print axioms Prescribes.outer31
#print axioms overlap31
#print axioms join31
#print axioms join31_facet
#print axioms join31_face
#print axioms join31_rat
#print axioms join31_skin
#print axioms join31_card
#print axioms join31_numbered
end
end PolyHex.LocalSplit
