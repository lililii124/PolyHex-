import MirrorTetFaces
import QuadNetJoin

/-!
# Closed contacts of the three upper triangles

Each surface triangle has one edge in the mirror. Its two remaining
edges run from the upper vertex to the two mirror endpoints.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection TrianglePlanes
noncomputable section

def tipSlot (k : Fin 3) (b : Bool) : Fin 4 :=
  if b then ![1,3,3] k else ![0,0,1] k

def tip (k : Fin 3) (b : Bool) : X := halfVertices (tipSlot k b)

theorem tip_zero : tip 0 false = i ∧ tip 0 true = j := ⟨rfl,rfl⟩
theorem tip_one : tip 1 false = i ∧ tip 1 true = m := ⟨rfl,rfl⟩
theorem tip_two : tip 2 false = j ∧ tip 2 true = m := ⟨rfl,rfl⟩

theorem tip_injective (k : Fin 3) : Function.Injective (tip k) := by
  intro b c h
  exact (by decide : ∀ k b c, tipSlot k b = tipSlot k c → b = c) k b c
    (half_indep.injective h)

theorem tip_ne (k : Fin 3) : tip k false ≠ tip k true :=
  fun h => Bool.false_ne_true (tip_injective k h)

theorem face_cover : (⋃ k, Tri (face k)) = flat '' surface P := by
  rw [← surface_cover,image_iUnion]
  simp only [flat_patch]

theorem segment_test (a b : Fin 4) (x : X) :
    x ∈ segment ℝ (halfVertices a) (halfVertices b) ↔
    x ∈ Tet halfVertices ∧ ∀ d, d ≠ a → d ≠ b → bary half_indep x d = 0 := by
  rw [← convexHull_pair,← image_pair,mem_subface half_indep]
  simp only [mem_insert_iff,mem_singleton_iff,not_or,← ne_eq,and_imp]

theorem tip_mem (k : Fin 3) (b : Bool) : tip k b ∈ Tri (face k) :=
  (tri_vertex k _).mpr ((by decide : ∀ k b, tipSlot k b ≠ omitted k) k b)

theorem tip_in (k l : Fin 3) (b : Bool) :
    tip k b ∈ Tri (face l) ↔ tipSlot k b ≠ omitted l :=
  tri_vertex l _

private theorem side_indices (k l : Fin 3) (ne : k ≠ l) :
    ∃ b c, tipSlot k b = tipSlot l c ∧ ∀ d : Fin 4,
      (d = 2 ∨ d = tipSlot k b) ↔ d ≠ omitted k ∧ d ≠ omitted l := by
  exact (by decide : ∀ k l, k ≠ l → ∃ b c, tipSlot k b = tipSlot l c ∧ ∀ d : Fin 4,
    (d = 2 ∨ d = tipSlot k b) ↔ d ≠ omitted k ∧ d ≠ omitted l) k l ne

theorem shared_side (k l : Fin 3) (ne : k ≠ l) :
    ∃ b c, tip k b = tip l c ∧ Tri (face k) ∩ Tri (face l) = segment ℝ u (tip k b) := by
  obtain ⟨b,c,hbc,test⟩ := side_indices k l ne
  refine ⟨b,c,congrArg halfVertices hbc,?_⟩
  change _ = segment ℝ (halfVertices 2) (halfVertices (tipSlot k b))
  ext x
  rw [mem_inter_iff,tri_mem,tri_mem,segment_test]
  constructor
  · rintro ⟨⟨hx,a⟩,_,d⟩
    refine ⟨hx,?_⟩
    intro r hr hs
    by_cases e : r = omitted k
    · rw [e,a]
    have e' : r = omitted l := by
      by_contra hn
      exact ((test r).mpr ⟨e,hn⟩).elim hr hs
    rw [e',d]
  · rintro ⟨hx,h⟩
    have right (r) (u : r = omitted k ∨ r = omitted l) : bary half_indep x r = 0 := by
      have fail : ¬ (r ≠ omitted k ∧ r ≠ omitted l) := fun hh => u.elim hh.1 hh.2
      obtain ⟨s,t⟩ := not_or.mp (mt (test r).mp fail)
      exact h r s t
    exact ⟨⟨hx,right _ (Or.inl rfl)⟩,hx,right _ (Or.inr rfl)⟩

theorem separation (k l : Fin 3) (ne : k ≠ l) :
    ∃ a b, Tri (face k) ∩ Tri (face l) ⊆ segment ℝ a b := by
  obtain ⟨b,_,_,h⟩ := shared_side k l ne
  exact ⟨u,tip k b,h.subset⟩

variable {J : Fin 3 → Type} (D : ∀ k, QuadNet (Tri (face k)) (J k))
  (side : ∀ k b, (D k).Edge u (tip k b))

include side in
theorem agree : QuadNet.Agree D := by
  intro k l ne x hx hy
  obtain ⟨b,c,e,t⟩ := shared_side k l ne
  exact ⟨u,tip k b,t.subset ⟨hx,hy⟩,side k b,e.symm ▸ side l c⟩

def net : QuadNet (flat '' surface P) (Σ k, J k) :=
  QuadNet.join D face_cover (agree D side) separation

theorem net_edge (a b : X) : (net D side).Edge a b ↔ ∃ k, (D k).Edge a b :=
  QuadNet.join_edge D face_cover (agree D side) separation

theorem net_rational : (net D side).Rational ↔ ∀ k, (D k).Rational :=
  QuadNet.join_rat D face_cover (agree D side) separation

#print axioms tip_zero
#print axioms tip_one
#print axioms tip_two
#print axioms tip_injective
#print axioms tip_ne
#print axioms face_cover
#print axioms segment_test
#print axioms tip_mem
#print axioms tip_in
#print axioms shared_side
#print axioms separation
#print axioms agree
#print axioms net
#print axioms net_edge
#print axioms net_rational

end
end PolyHex.MirrorTet
