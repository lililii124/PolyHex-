import TurnBands
import PlaneCheck
import Mathlib.Analysis.Convex.Join

/-!
# Intersections inside a pyramid turn

For each middle layer the normal of its first and last outgoing
edges places the preceding and following layers on opposite sides.
Two further planes separate all three nonconsecutive pairs.
-/

namespace PolyHex.Turns
open Set HexSupport.Integer
noncomputable section

private def below (n : Point) (h : ℤ) (P : Quad) : Prop :=
  ∀ i, dot n (P.vertex i) < h

private def above (n : Point) (h : ℤ) (P : Quad) : Prop :=
  ∀ i, h < dot n (P.vertex i)

private def level (n : Point) (h : ℤ) (P : Quad) : Prop :=
  ∀ i, dot n (P.vertex i) = h

private instance (n : Point) (h : ℤ) (P : Quad) : Decidable (below n h P) := by
  unfold below
  infer_instance

private instance (n : Point) (h : ℤ) (P : Quad) : Decidable (above n h P) := by
  unfold above
  infer_instance

private instance (n : Point) (h : ℤ) (P : Quad) : Decidable (level n h P) := by
  unfold level
  infer_instance

private def outward (P : Quad) := cross (sub P.b P.a) (sub P.d P.a)

private theorem middle_planes (b : Bool) (k : Fin 3) :
    let P := caps b k.castSucc.succ
    let n := outward P
    let h := dot n P.a
    below n h (caps b k.castSucc.castSucc) ∧ level n h P ∧
      above n h (caps b k.succ.succ) := by
  cases b <;> fin_cases k <;> decide

private def remote_normal (i : Fin 4) : Point :=
  if i = 0 then ⟨0,0,1⟩ else ⟨0,-1,1⟩

private def remote_height (b : Bool) (i : Fin 4) : ℤ :=
  (if i = 0 then 13 else 61) * (turn b).den

private theorem remote_planes (b : Bool) (i j : Fin 4) :
    let n := remote_normal i
    let h := remote_height b i
    i.val + 1 < j.val →
      below n h (caps b i.castSucc) ∧ below n h (caps b i.succ) ∧
      above n h (caps b j.castSucc) ∧ above n h (caps b j.succ) := by
  cases b <;> fin_cases i <;> fin_cases j <;> decide

private theorem below_plate {n : Point} {h : ℤ} {b : Bool} {k : Fin 5}
    (ok : below n h (caps b k)) :
    plate b k ⊆ {x | cut n x < (h : ℝ) / (turn b).den} := by
  apply convexHull_min _ (convex_halfSpace_lt (cut n).isLinear _)
  rintro _ ⟨i,rfl⟩
  change cut n (((caps b k).vertex i).real _) < _
  rw [cut_real]
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr (ok i)) (Int.cast_pos.mpr (den_pos b))

private theorem above_plate {n : Point} {h : ℤ} {b : Bool} {k : Fin 5}
    (ok : above n h (caps b k)) :
    plate b k ⊆ {x | (h : ℝ) / (turn b).den < cut n x} := by
  apply convexHull_min _ (convex_halfSpace_gt (cut n).isLinear _)
  rintro _ ⟨i,rfl⟩
  change _ < cut n (((caps b k).vertex i).real _)
  rw [cut_real]
  exact div_lt_div_of_pos_right (Int.cast_lt.mpr (ok i)) (Int.cast_pos.mpr (den_pos b))

private theorem level_plate {n : Point} {h : ℤ} {b : Bool} {k : Fin 5}
    (ok : level n h (caps b k)) :
    plate b k ⊆ {x | cut n x = (h : ℝ) / (turn b).den} := by
  apply convexHull_min _ (convex_hyperplane (cut n).isLinear _)
  rintro _ ⟨i,rfl⟩
  change cut n (((caps b k).vertex i).real _) = _
  rw [cut_real,ok i]

theorem remote (b : Bool) {i j : Fin 4} (gap : i.val + 1 < j.val) :
    Disjoint (band b i) (band b j) := by
  obtain ⟨a,c,d,e⟩ := remote_planes b i j gap
  have lo := convexHull_min (union_subset (below_plate a) (below_plate c))
    (convex_halfSpace_lt (cut (remote_normal i)).isLinear _)
  have hi := convexHull_min (union_subset (above_plate d) (above_plate e))
    (convex_halfSpace_gt (cut (remote_normal i)).isLinear _)
  rw [band_hull,band_hull]
  exact disjoint_left.mpr (fun _ x y => lt_asymm (α := ℝ) (lo x) (hi y))

theorem apart (b : Bool) {i j : Fin 4}
    (gap : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
    Disjoint (band b i) (band b j) :=
  gap.elim (remote b) (fun g => (remote b g).symm)

/-- Two successive bands have no contact outside the shared plate.
    Strict separation on the lower layer forces its mixing weight to zero. -/
private theorem join_inter {A B C : Set Cubical.X} {L : Cubical.X →ₗ[ℝ] ℝ} {c : ℝ}
    (ca : Convex ℝ A) (cb : Convex ℝ B) (na : A.Nonempty) (nb : B.Nonempty)
    (low : A ⊆ {x | L x < c}) (mid : B ⊆ {x | L x = c})
    (high : C ⊆ {x | c < L x}) :
    convexHull ℝ (A ∪ B) ∩ convexHull ℝ (B ∪ C) = B := by
  refine Subset.antisymm ?_ (subset_inter
    (subset_union_right.trans (subset_convexHull ℝ _))
    (subset_union_left.trans (subset_convexHull ℝ _)))
  rintro x ⟨left,right⟩
  have above' : B ∪ C ⊆ {y | c ≤ L y} :=
    union_subset (fun y h => show c ≤ L y from (mid h : L y = c).symm.le)
      (fun y h => show c ≤ L y from (high h : c < L y).le)
  have large : c ≤ L x := convexHull_min above' (convex_halfSpace_ge L.isLinear _) right
  rw [ca.convexHull_union cb na nb] at left
  obtain ⟨y,hy,z,hz,u,v,hu,_,mass,rfl⟩ := mem_convexJoin.mp left
  rcases hu.eq_or_lt with eq|pos
  · rw [← eq,zero_add] at mass
    rw [← eq,mass,zero_smul,one_smul,zero_add]
    exact hz
  · apply False.elim
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,show L z = c from mid hz] at large
    have small : u * L y + v * c < u * c + v * c :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (low hy : L y < c) pos) le_rfl
    rw [← add_mul,mass,one_mul] at small
    exact small.not_le large

theorem plate_nonempty (b : Bool) (k : Fin 5) : (plate b k).Nonempty :=
  ⟨_,subset_convexHull ℝ _ (mem_range_self 0)⟩

theorem adjacent (b : Bool) (k : Fin 3) :
    band b k.castSucc ∩ band b k.succ = plate b k.castSucc.succ := by
  obtain ⟨lo,eq,hi⟩ := middle_planes b k
  rw [band_hull,band_hull]
  exact join_inter (plate_convex _ _) (plate_convex _ _)
    (plate_nonempty _ _) (plate_nonempty _ _) (below_plate lo) (level_plate eq) (above_plate hi)

theorem next_band (b : Bool) {i j : Fin 4} (next : i.val + 1 = j.val) :
    band b i ∩ band b j = plate b i.succ := by
  let k : Fin 3 := ⟨i.val,by omega⟩
  have left : k.castSucc = i := Fin.ext rfl
  have right : k.succ = j := Fin.ext next
  rw [← left,← right]
  exact adjacent b k

#print axioms adjacent
#print axioms next_band
#print axioms plate_nonempty
#print axioms middle_planes
#print axioms remote_planes
#print axioms remote
#print axioms apart

end
end PolyHex.Turns
