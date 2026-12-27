import WeightedHalfSplitFan

/-!
# All six internal contacts of the unconditional two-plus-two split

Four new triangles use the direct and three-piece prescriptions. A
fifth triangle occurs in both direct pieces. The remaining shared
triangle is covered by the same three fans on its two sides.
-/
namespace PolyHex.LocalSplit
open Set StellarMap
open Prescribed (HexFilling Tri)
open Cubical (X)
open RealWeights (arithmetic Positive)
open Weights (plan22)
open WeightedTriangle (Carried)
noncomputable section

def allocation22 (p : PieceR) := plan22 arithmetic p
  ⟨arithmetic.one,arithmetic.one⟩ ⟨arithmetic.one,arithmetic.one⟩
  ⟨arithmetic.one,arithmetic.one,arithmetic.one⟩

variable {v : Tet} {a b : Coeff} {p : PieceR} {J : Fin 4 → Type}

structure Branch22 (v : Tet) (a b : Coeff) (p : PieceR)
    (L : ∀ r, HexFilling (hull (two.tet v a r)) (J r)) : Prop where
  left : Prescribes (L 0) (two.tet v a 0) (allocation22 p).direct0
  right : Prescribes (L 1) (two.tet v a 1) (allocation22 p).direct1
  first : Skin31 (L 2) (two.tet v a 2) b (allocation22 p).side0
  second : Skin31 (L 3) (two.tet v a 3) b (allocation22 p).side1

variable (hv : AffineIndependent ℝ v) (ha : Inside a) (hb : FaceCenter b)
    (L : ∀ r, HexFilling (hull (two.tet v a r)) (J r)) (skin : Branch22 v a b p L)

include hv ha hb skin in
theorem overlap22_fan :
    Common (L 2) (L 3) (hull (two.tet v a 2) ∩ hull (two.tet v a 3)) := by
  let w := two.tet v a 2
  let e := (allocation22 p).side0.edges
  let f := (allocation22 p).side0.atD
  have left : FanSkin (L 2) (fun i => w i.castSucc) (evaluate w b) e f := skin.first.2
  have eq : (fun i : Fin 3 => w i.castSucc) = (fun i : Fin 3 => two.tet v a 3 i.castSucc) := by
    funext i
    fin_cases i <;> rfl
  have right : FanSkin (L 3) (fun i => w i.castSucc) (evaluate w b) e f := by
    rw [eq]
    change FanSkin _ _ (evaluate (two.tet v a 2) b) _ _
    rw [common22 v a hb]
    exact skin.second.2
  rw [cut22_shared hv ha]
  exact FanSkin.common (two.independent hv ha.simplex 2 (ha.positive _)) hb left right

include hv ha hb skin in
theorem overlap22_lt (i j : Fin 4) (lt : i < j) :
    Common (L i) (L j) (hull (two.tet v a i) ∩ hull (two.tet v a j)) := by
  rcases (by decide : ∀ i j : Fin 4, i < j →
    i=0 ∧ j=1 ∨ i=0 ∧ j=2 ∨ i=0 ∧ j=3 ∨ i=1 ∧ j=2 ∨ i=1 ∧ j=3 ∨ i=2 ∧ j=3) i j lt with
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [cut22_triangle hv ha 0 1 2 3 (by decide) (by decide) (by decide) (by decide),
      ← branch_tri]
    exact Common.carried (skin.left.2 0) (skin.right.2 0)
  · rw [cut22_triangle hv ha 0 2 0 2 (by decide) (by decide) (by decide) (by decide),
      ← tri_rotate]
    exact Common.carried (skin.left.1 0) (skin.first.1 0)
  · rw [cut22_triangle hv ha 0 3 0 3 (by decide) (by decide) (by decide) (by decide),
      ← tri_rotate]
    exact Common.carried (skin.left.1 1) (skin.second.1 0)
  · rw [cut22_triangle hv ha 1 2 1 2 (by decide) (by decide) (by decide) (by decide),
      ← tri_rotate]
    exact Common.carried (skin.right.1 0) (skin.first.1 1)
  · rw [cut22_triangle hv ha 1 3 1 3 (by decide) (by decide) (by decide) (by decide),
      ← tri_rotate]
    exact Common.carried (skin.right.1 1) (skin.second.1 1)
  · exact overlap22_fan hv ha hb L skin

include hv ha hb skin in
theorem overlap22 (i j : Fin 4) (ne : i ≠ j) :
    Common (L i) (L j) (hull (two.tet v a i) ∩ hull (two.tet v a j)) := by
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact overlap22_lt hv ha hb L skin i j lt
  · rw [inter_comm]
    exact (overlap22_lt hv ha hb L skin j i gt).symm

def join22 : HexFilling (hull v) (Σ r, J r) :=
  two.join hv ha.simplex (active22 ha) L (overlap22 hv ha hb L skin)

theorem join22_facet {S} : (join22 hv ha hb L skin).HasFacet S ↔ ∃ i, (L i).HasFacet S :=
  two.join_facet hv ha.simplex (active22 ha) L _

theorem join22_rat : (join22 hv ha hb L skin).Rational ↔ ∀ i, (L i).Rational :=
  two.join_rat hv ha.simplex (active22 ha) L _

theorem join22_skin : Prescribes (join22 hv ha hb L skin) v p := by
  have inc (i) (S) (u : (L i).HasFacet S) : (join22 hv ha hb L skin).HasFacet S :=
    (join22_facet hv ha hb L skin).mpr ⟨i,u⟩
  constructor
  · intro k
    fin_cases k
    · exact carried_mono (skin.first.1 2) (inc 2)
    · exact carried_mono (skin.second.1 2) (inc 3)
  · intro k
    fin_cases k
    · exact carried_mono (skin.left.2 1) (inc 0)
    · exact carried_mono (skin.right.2 1) (inc 1)

def count22 (n : ℕ) : Fin 4 → ℕ := ![n,n,3*n,3*n]

theorem join22_card (n : ℕ) : Nat.card (Σ i, Fin (count22 n i)) = 8 * n := by
  rw [four_card]
  simp [count22]
  omega

theorem join22_numbered {n : ℕ}
    (L : ∀ r, HexFilling (hull (two.tet v a r)) (Fin (count22 n r)))
    (skin : Branch22 v a b p L) (hv : AffineIndependent ℝ v) (ha : Inside a) (hb : FaceCenter b) :
    ∃ H : HexFilling (hull v) (Fin (8*n)), Prescribes H v p ∧
      (H.Rational ↔ ∀ i, (L i).Rational) ∧ (∀ S, H.HasFacet S ↔ ∃ i, (L i).HasFacet S) := by
  let e := (Finite.equivFinOfCardEq (join22_card n)).symm
  let M := join22 hv ha hb L skin
  refine ⟨M.reindex e,(join22_skin hv ha hb L skin).mono (fun S => (M.reindex_facet e S).mpr),
    (M.reindex_rat e).trans (join22_rat hv ha hb L skin),fun S => ?_⟩
  exact (M.reindex_facet e S).trans (join22_facet hv ha hb L skin)

#print axioms allocation22
#print axioms overlap22_fan
#print axioms overlap22_lt
#print axioms overlap22
#print axioms join22
#print axioms join22_facet
#print axioms join22_rat
#print axioms join22_skin
#print axioms join22_card
#print axioms join22_numbered
end
end PolyHex.LocalSplit
