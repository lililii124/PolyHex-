import Cubical
import Mathlib.Tactic.Ring

/-!
  A concrete one-cell cubical mesh of the closed unit cube in real three-space.
  The proof reconstructs the hull by coordinate interpolation. Extremality
  forces any coordinate equal to zero or one to stay fixed along an open
  segment. A complementary pair of corners has the same midpoint after an
  exchange of coordinates, which supplies the face-walk condition.
-/

open Set
namespace PolyHex.CubeExample
open Cubical
noncomputable section


def cube : Set X := Icc (0 : X) 1

def coords (u : Corner) : Fin 3 → Bool := ![u.1, u.2.1, u.2.2]

def val (b : Bool) : ℝ := if b then 1 else 0

def corner (u : Corner) : X := fun i => val (coords u i)

private theorem val_injective : Function.Injective val := by
  intro a b h
  cases a <;> cases b <;> simp [val] at *

theorem corner_injective : Function.Injective corner := by
  intro u v h
  exact Prod.ext (val_injective (congrFun h 0))
    (Prod.ext (val_injective (congrFun h 1)) (val_injective (congrFun h 2)))

private theorem val_bounds (b : Bool) : val b ∈ Icc (0 : ℝ) 1 := by
  cases b <;> simp [val]

theorem corner_mem (u : Corner) : corner u ∈ cube :=
  ⟨fun i => (val_bounds (coords u i)).1, fun i => (val_bounds (coords u i)).2⟩

private theorem bounds {x : X} (hx : x ∈ cube) (i : Fin 3) : x i ∈ Icc (0 : ℝ) 1 :=
  ⟨hx.1 i, hx.2 i⟩

theorem cube_convex : Convex ℝ cube := convex_Icc _ _
theorem cube_closed : IsClosed cube := isClosed_Icc

/-- In particular the cell is full-dimensional in the ambient sup metric. -/
theorem center_interior : (fun _ : Fin 3 => (1/2 : ℝ)) ∈ interior cube := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1/2, half_pos (by exact zero_lt_one), ?_⟩
  intro x hx
  have h (i : Fin 3) : 0 ≤ x i ∧ x i ≤ 1 := by
    have hi : dist (x i) (1/2) < 1/2 :=
      lt_of_le_of_lt (dist_le_pi_dist x (fun _ => (1/2 : ℝ)) i) (Metric.mem_ball.mp hx)
    rw [Real.dist_eq] at hi
    obtain ⟨hl,hr⟩ := abs_lt.mp hi
    constructor <;> linarith
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private theorem adj_axis : ∀ u v : Corner, Adj u v → u ≠ v ∧
    ∃ i, coords u i ≠ coords v i ∧ ∀ j, j ≠ i → coords u j = coords v j := by
  decide

private theorem adj_walk : ∀ u v : Corner, u ≠ v →
    (u = first u v ∨ v = first u v) → (u = second u v ∨ v = second u v) → Adj u v := by
  decide

private theorem axis_mem {x p q : X} (i : Fin 3) (h0 : p i = 0) (h1 : q i = 1)
    (he : ∀ j, j ≠ i → p j = q j) (hx : x i ∈ Icc (0 : ℝ) 1)
    (hfix : ∀ j, j ≠ i → x j = p j) : x ∈ segment ℝ p q := by
  rw [segment_eq_image]
  refine ⟨x i, hx, ?_⟩
  funext j
  change (1 - x i) * p j + x i * q j = x j
  by_cases hji : j = i
  · rw [hji, h0, h1, mul_zero, mul_one, zero_add]
  · rw [← he j hji, ← add_mul, sub_add_cancel, one_mul, hfix j hji]

private theorem scalar_lock {x y a d : ℝ} (b : Bool) (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (ha : 0 < a) (hd : 0 < d) (had : a + d = 1)
    (he : a * x + d * y = val b) : x = val b := by
  apply mul_left_cancel₀ (ne_of_gt ha)
  cases b
  · change a * x + d * y = 0 at he
    change a * x = a * 0
    rw [mul_zero]
    exact le_antisymm (by linarith only [he, mul_nonneg hd.le hy.1]) (mul_nonneg ha.le hx.1)
  · change a * x + d * y = 1 at he
    change a * x = a * 1
    exact le_antisymm (mul_le_mul_of_nonneg_left hx.2 ha.le)
      (by linarith only [he, had, mul_le_mul_of_nonneg_left hy.2 hd.le])

private theorem lock {x y z : X} (hx : x ∈ cube) (hy : y ∈ cube)
    (hs : z ∈ openSegment ℝ x y) (i : Fin 3) (b : Bool) (hz : z i = val b) :
    x i = val b ∧ y i = val b := by
  obtain ⟨a,d,ha,hd,had,h⟩ := hs
  have he : a * x i + d * y i = val b := (congrFun h i).trans hz
  exact ⟨scalar_lock b (bounds hx i) (bounds hy i) ha hd had he,
    scalar_lock b (bounds hy i) (bounds hx i) hd ha ((add_comm _ _).trans had)
      ((add_comm _ _).trans he)⟩

theorem corner_extreme (u : Corner) : corner u ∈ cube.extremePoints ℝ := by
  refine ⟨corner_mem u, ?_⟩
  intro x hx y hy hs
  exact ⟨funext (fun i => (lock hx hy hs i (coords u i) rfl).1),
         funext (fun i => (lock hx hy hs i (coords u i) rfl).2)⟩

/-- Interpolate successively parallel to the three coordinate axes. -/
theorem cube_hull : cube = convexHull ℝ (range corner) := by
  apply Subset.antisymm
  · intro x hx
    let C := convexHull ℝ (range corner)
    have hC : Convex ℝ C := convex_convexHull ℝ _
    have h₀ (u : Corner) : corner u ∈ C := subset_convexHull ℝ _ (mem_range_self u)
    have h₁ (b c : Bool) : ![x 0, val b, val c] ∈ C := by
      apply hC.segment_subset (h₀ (false,b,c)) (h₀ (true,b,c))
      refine axis_mem 0 rfl rfl ?_ (bounds hx 0) ?_
      all_goals intro j hj; fin_cases j <;> first | rfl | exact False.elim (hj rfl)
    have h₂ (c : Bool) : ![x 0, x 1, val c] ∈ C := by
      apply hC.segment_subset (h₁ false c) (h₁ true c)
      refine axis_mem 1 rfl rfl ?_ (bounds hx 1) ?_
      all_goals intro j hj; fin_cases j <;> first | rfl | exact False.elim (hj rfl)
    apply hC.segment_subset (h₂ false) (h₂ true)
    refine axis_mem 2 rfl rfl ?_ (bounds hx 2) ?_
    all_goals intro j hj; fin_cases j <;> first | rfl | exact False.elim (hj rfl)
  · apply convexHull_min _ cube_convex
    rintro _ ⟨u,rfl⟩
    exact corner_mem u

private theorem fixed_segment {p q z : X} (hz : z ∈ segment ℝ p q)
    (i : Fin 3) (hpq : p i = q i) : z i = p i := by
  obtain ⟨a,b,_,_,hab,rfl⟩ := hz
  change a * p i + b * q i = p i
  rw [← hpq, ← add_mul, hab, one_mul]

private theorem axis_extreme (u v : Corner) (i : Fin 3)
    (h0 : corner u i = 0) (h1 : corner v i = 1)
    (he : ∀ j, j ≠ i → corner u j = corner v j) :
    IsExtreme ℝ cube (segment ℝ (corner u) (corner v)) := by
  refine ⟨cube_convex.segment_subset (corner_mem u) (corner_mem v), ?_⟩
  intro x hx y hy z hz hs
  have h (j : Fin 3) (hj : j ≠ i) : x j = corner u j ∧ y j = corner u j :=
    lock hx hy hs j (coords u j) (fixed_segment hz j (he j hj))
  exact ⟨axis_mem i h0 h1 he (bounds hx i) (fun j hj => (h j hj).1),
    axis_mem i h0 h1 he (bounds hy i) (fun j hj => (h j hj).2)⟩

private theorem orient : ∀ b c : Bool, b ≠ c → (b = false ∧ c = true) ∨
    (b = true ∧ c = false) := by decide

theorem adj_extreme {u v : Corner} (h : Adj u v) :
    u ≠ v ∧ IsExtreme ℝ cube (segment ℝ (corner u) (corner v)) := by
  obtain ⟨hne,i,hi,he⟩ := adj_axis u v h
  refine ⟨hne, ?_⟩
  rcases orient _ _ hi with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact axis_extreme u v i (congrArg val ha) (congrArg val hb)
      (fun j hj => congrArg val (he j hj))
  · rw [segment_symm]
    exact axis_extreme v u i (congrArg val hb) (congrArg val ha)
      (fun j hj => congrArg val (he j hj).symm)

/-- An exchange of complementary coordinates leaves the midpoint unchanged. -/
private theorem exchange {S : Set X} (hC : Convex ℝ S) (hS : IsExtreme ℝ cube S)
    {u v : Corner} (hu : corner u ∈ S) (hv : corner v ∈ S) (a b : Corner)
    (he : corner u + corner v = corner a + corner b) : corner a ∈ S := by
  have hpos : (0 : ℝ) < 2⁻¹ := inv_pos.mpr two_pos
  have hsum : (2 : ℝ)⁻¹ + 2⁻¹ = 1 := by ring
  have hm := hC hu hv hpos.le hpos.le hsum
  rw [← smul_add, he, smul_add] at hm
  exact (hS.2 (corner_mem a) (corner_mem b) hm ⟨_,_,hpos,hpos,hsum,rfl⟩).1

theorem face_walk (S : Set X) (hC : Convex ℝ S) (hS : IsExtreme ℝ cube S)
    (u v : Corner) (hu : corner u ∈ S) (hv : corner v ∈ S) :
    corner (first u v) ∈ S ∧ corner (second u v) ∈ S := by
  constructor
  · apply exchange hC hS hu hv _ (first v u)
    funext i
    fin_cases i
    · exact add_comm (val u.1) (val v.1)
    · rfl
    · rfl
  · apply exchange hC hS hu hv _ (second v u)
    funext i
    fin_cases i
    · exact add_comm (val u.1) (val v.1)
    · exact add_comm (val u.2.1) (val v.2.1)
    · rfl

theorem edges (u v : Corner) : Adj u v ↔
    u ≠ v ∧ IsExtreme ℝ cube (segment ℝ (corner u) (corner v)) := by
  refine ⟨adj_extreme, ?_⟩
  rintro ⟨hne,he⟩
  obtain ⟨hf,hs⟩ := face_walk _ (convex_segment _ _) he u v
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  have endpoint (w : Corner) (hw : corner w ∈ segment ℝ (corner u) (corner v)) :
      u = w ∨ v = w := by
    have h := (mem_extremePoints_iff_forall_segment.mp (corner_extreme w)).2
      (corner u) (corner_mem u) (corner v) (corner_mem v) hw
    exact h.imp (fun ha => corner_injective ha) (fun hb => corner_injective hb)
  exact adj_walk u v hne (endpoint _ hf) (endpoint _ hs)

def cell : HexCell where
  corner := corner
  injective := corner_injective
  body := cube
  hull := cube_hull
  closed := cube_closed
  extreme := corner_extreme
  edges := edges
  face_walk := face_walk

def mesh : Mesh cube (Fin 1) where
  cell := fun _ => cell
  cover := fun _ => ⟨fun h => ⟨0,h⟩, fun ⟨_,h⟩ => h⟩
  meet := by
    intro i j
    change IsExtreme ℝ cube (cube ∩ cube)
    rw [inter_self]

theorem one_cell : Nonempty (Mesh cube (Fin 1)) := ⟨mesh⟩

#print axioms corner_injective
#print axioms cube_closed
#print axioms center_interior
#print axioms cube_hull
#print axioms corner_extreme
#print axioms edges
#print axioms face_walk
#print axioms cell
#print axioms mesh
#print axioms one_cell

end
end PolyHex.CubeExample
