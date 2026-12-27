import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The five unweighted quadrilaterals on one half of the triangle in Section 7. -/

namespace PolyHex.Template

open Set
noncomputable section

abbrev P := ℝ × ℝ

inductive Tile where
  | core | bottom | slant | upper | lower
  deriving DecidableEq

open Tile

structure Quad where
  a : P
  b : P
  c : P
  d : P

def quad : Tile → Quad
  | core   => ⟨(2,2), (6,2), (2,6), (1,4)⟩
  | bottom => ⟨(0,0), (10,0), (6,2), (2,2)⟩
  | slant  => ⟨(10,0), (0,10), (2,6), (6,2)⟩
  | upper  => ⟨(0,10), (0,5), (1,4), (2,6)⟩
  | lower  => ⟨(0,5), (0,0), (2,2), (1,4)⟩

def Quad.vertices (q : Quad) : Set P := {q.a,q.b,q.c,q.d}

def turn (a b p : P) : ℝ :=
  (b.1-a.1)*(p.2-a.2) - (b.2-a.2)*(p.1-a.1)

def Quad.minimumTurn (q : Quad) :=
  min (min (turn q.a q.b q.c) (turn q.b q.c q.d))
      (min (turn q.c q.d q.a) (turn q.d q.a q.b))

def minimum : Tile → ℝ
  | core => 4
  | bottom => 8
  | slant => 8
  | upper => 3
  | lower => 1

theorem strict_turns (i : Tile) :
    (quad i).minimumTurn = minimum i ∧ 0 < minimum i := by
  cases i <;> norm_num [Quad.minimumTurn, turn, quad, minimum, min_def]

def halfPlane (a b c : ℝ) : Set P := {p | a*p.1 + b*p.2 ≤ c}

def triangle : Set P :=
  halfPlane (-1) 0 0 ∩ halfPlane 0 (-1) 0 ∩ halfPlane 1 1 10

/-- Each row is the intersection of its four oriented half-planes.
    The equivalence with the four-vertex convex hull is proved below. -/
def cell : Tile → Set P
  | core   => halfPlane 0 (-1) (-2) ∩ halfPlane 1 1 8 ∩
              halfPlane (-2) 1 2 ∩ halfPlane (-2) (-1) (-6)
  | bottom => halfPlane 0 (-1) 0 ∩ halfPlane 1 2 10 ∩
              halfPlane 0 1 2 ∩ halfPlane (-1) 1 0
  | slant  => halfPlane 1 1 10 ∩ halfPlane (-2) (-1) (-10) ∩
              halfPlane (-1) (-1) (-8) ∩ halfPlane (-1) (-2) (-10)
  | upper  => halfPlane (-1) 0 0 ∩ halfPlane (-1) (-1) (-5) ∩
              halfPlane 2 (-1) (-2) ∩ halfPlane 2 1 10
  | lower  => halfPlane (-1) 0 0 ∩ halfPlane 1 (-1) 0 ∩
              halfPlane 2 1 6 ∩ halfPlane 1 1 5

private theorem plane_convex (a b c : ℝ) : Convex ℝ (halfPlane a b c) := by
  intro x hx y hy s t hs ht hst
  change a*x.1 + b*x.2 ≤ c at hx
  change a*y.1 + b*y.2 ≤ c at hy
  change a*(s*x.1 + t*y.1) + b*(s*x.2 + t*y.2) ≤ c
  calc
    _ = s*(a*x.1 + b*x.2) + t*(a*y.1 + b*y.2) := by ring
    _ ≤ s*c+t*c := add_le_add (mul_le_mul_of_nonneg_left hx hs) (mul_le_mul_of_nonneg_left hy ht)
    _ = c := by rw [← add_mul, hst, one_mul]

theorem cell_convex (i : Tile) : Convex ℝ (cell i) := by
  cases i <;> exact (((plane_convex _ _ _).inter (plane_convex _ _ _)).inter
    (plane_convex _ _ _)).inter (plane_convex _ _ _)

theorem cell_closed (i : Tile) : IsClosed (cell i) := by
  have cl (a b c : ℝ) : IsClosed (halfPlane a b c) :=
    isClosed_le ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)) continuous_const
  cases i <;> exact (((cl _ _ _).inter (cl _ _ _)).inter (cl _ _ _)).inter (cl _ _ _)

/-- A directed triangle test with explicit barycentric reconstruction. -/
private def inside (a b c p : P) : Prop :=
  0 < turn a b c ∧ 0 ≤ turn b c p ∧ 0 ≤ turn c a p ∧ 0 ≤ turn a b p

private theorem triangle_mem {a b c p : P} {S : Set P}
    (cv : Convex ℝ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : inside a b c p) : p ∈ S := by
  obtain ⟨pos,hu,hv,hw⟩ := h
  let u := turn b c p / turn a b c
  let v := turn c a p / turn a b c
  let w := turn a b p / turn a b c
  have sum : u + (v + w) = 1 := by
    unfold u v w
    rw [← add_div, ← add_div, div_eq_iff pos.ne']
    unfold turn
    ring
  have eq : u • a + (v • b + w • c) = p := by
    apply Prod.ext
    · change u*a.1 + (v*b.1 + w*c.1) = p.1
      unfold u v w
      field_simp [pos.ne']
      unfold turn
      ring
    · change u*a.2 + (v*b.2 + w*c.2) = p.2
      unfold u v w
      field_simp [pos.ne']
      unfold turn
      ring
  have result := cv.sum_mem (t := Finset.univ)
    (w := ![u,v,w]) (z := ![a,b,c]) (by
      intro i _
      fin_cases i
      · exact div_nonneg hu pos.le
      · exact div_nonneg hv pos.le
      · exact div_nonneg hw pos.le)
    (by simpa [Fin.sum_univ_succ] using sum)
    (by intro i _; fin_cases i <;> first | exact ha | exact hb | exact hc)
  simpa [Fin.sum_univ_succ,eq] using result

set_option maxHeartbeats 1200000 in
private theorem either_triangle (i : Tile) (p : P) (h : p ∈ cell i) :
    let q := quad i
    inside q.a q.b q.c p ∨ inside q.a q.c q.d p := by
  by_cases cut : 0 ≤ turn (quad i).c (quad i).a p
  · left
    cases i <;> simp only [quad, inside, turn, cell, halfPlane, mem_inter_iff,
      mem_setOf_eq] at h cut ⊢ <;> rcases h with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ <;>
        refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · right
    cases i <;> simp only [quad, inside, turn, cell, halfPlane, mem_inter_iff,
      mem_setOf_eq] at h cut ⊢ <;> rcases h with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ <;>
        refine ⟨?_,?_,?_,?_⟩ <;> linarith

set_option maxHeartbeats 1200000 in
theorem cell_hull (i : Tile) : cell i = convexHull ℝ (quad i).vertices := by
  apply Subset.antisymm
  · intro p hp
    have cv := convex_convexHull ℝ (quad i).vertices
    have inclusion := subset_convexHull ℝ (quad i).vertices
    have a := inclusion (show (quad i).a ∈ (quad i).vertices by simp [Quad.vertices])
    have b := inclusion (show (quad i).b ∈ (quad i).vertices by simp [Quad.vertices])
    have c := inclusion (show (quad i).c ∈ (quad i).vertices by simp [Quad.vertices])
    have d := inclusion (show (quad i).d ∈ (quad i).vertices by simp [Quad.vertices])
    rcases either_triangle i p hp with left | right
    · exact triangle_mem cv a b c left
    · exact triangle_mem cv a c d right
  · apply convexHull_min _ (cell_convex i)
    cases i <;> norm_num [quad, Quad.vertices, insert_subset_iff, cell, halfPlane]

theorem triangle_hull : triangle = convexHull ℝ ({(0,0), (10,0), (0,10)} : Set P) := by
  apply Subset.antisymm
  · intro p h
    have sub := subset_convexHull ℝ ({(0,0), (10,0), (0,10)} : Set P)
    refine triangle_mem (convex_convexHull ℝ _)
      (sub (by simp : ((0,0) : P) ∈ _)) (sub (by simp : ((10,0) : P) ∈ _))
      (sub (by simp : ((0,10) : P) ∈ _)) ?_
    simp only [triangle, halfPlane, mem_inter_iff, mem_setOf_eq, inside, turn] at h ⊢
    rcases h with ⟨⟨h₁,h₂⟩,h₃⟩
    refine ⟨?_,?_,?_,?_⟩ <;> linarith
  · apply convexHull_min _ (((plane_convex _ _ _).inter
      (plane_convex _ _ _)).inter (plane_convex _ _ _))
    norm_num [insert_subset_iff,halfPlane]

set_option maxHeartbeats 1800000 in
/-- Classify points by the supporting lines. Non-strict tests keep all
    boundary points, including the collinear midpoint of the outer median. -/
theorem coverage (p : P) : p ∈ triangle ↔ ∃ i, p ∈ cell i := by
  constructor
  · intro h
    simp only [triangle, halfPlane, mem_inter_iff, mem_setOf_eq] at h
    rcases h with ⟨⟨h₁,h₂⟩,h₃⟩
    by_cases a : 8 ≤ p.1 + p.2
    · by_cases b : 10 ≤ p.1 + 2*p.2
      · by_cases c : 10 ≤ 2*p.1 + p.2
        · refine ⟨slant, ?_⟩
          simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
          refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
        · refine ⟨upper, ?_⟩
          simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
          refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
      · refine ⟨bottom, ?_⟩
        simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
        refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
    · by_cases b : p.2 ≤ 2
      · by_cases c : p.2 ≤ p.1
        · refine ⟨bottom, ?_⟩
          simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
          refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
        · refine ⟨lower, ?_⟩
          simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
          refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
      · by_cases c : 2*p.1 + 2 ≤ p.2
        · by_cases d : 5 ≤ p.1 + p.2
          · refine ⟨upper, ?_⟩
            simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
            refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
          · refine ⟨lower, ?_⟩
            simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
            refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
        · by_cases d : 6 ≤ 2*p.1 + p.2
          · refine ⟨core, ?_⟩
            simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
            refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
          · refine ⟨lower, ?_⟩
            simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq]
            refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith
  · rintro ⟨i,h⟩
    cases i <;> simp only [cell,triangle,halfPlane,mem_inter_iff,mem_setOf_eq] at h ⊢ <;>
      rcases h with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ <;> refine ⟨⟨?_,?_⟩,?_⟩ <;> linarith

/-- A separating line with identical traces on its two sides. The
    trace may be empty, as for the two pairs of opposite outer tiles. -/
private def form (a b : ℝ) (p : P) := a*p.1 + b*p.2

private structure Barrier (L R : Set P) (a b c : ℝ) : Prop where
  normal : a ≠ 0 ∨ b ≠ 0
  low : ∀ p ∈ L, form a b p ≤ c
  high : ∀ p ∈ R, c ≤ form a b p
  trace : ∀ p, form a b p = c → (p ∈ L ↔ p ∈ R)

variable {L R : Set P} {a b c : ℝ}

private theorem Barrier.flip (h : Barrier L R a b c) :
    Barrier R L (-a) (-b) (-c) := by
  have eq (p : P) : form (-a) (-b) p = -form a b p := by unfold form; ring
  refine ⟨h.normal.imp (fun n => neg_ne_zero.mpr n) (fun n => neg_ne_zero.mpr n), ?_, ?_, ?_⟩
  · intro p hp
    rw [eq]
    exact neg_le_neg (h.high p hp)
  · intro p hp
    rw [eq]
    exact neg_le_neg (h.low p hp)
  · intro p hp
    rw [eq] at hp
    exact (h.trace p (neg_inj.mp hp)).symm

private theorem Barrier.face (h : Barrier L R a b c) : IsExtreme ℝ L (L ∩ R) := by
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy z hz hs
  have zline := le_antisymm (h.low z hz.1) (h.high z hz.2)
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := hs
  have comb : s * form a b x + t * form a b y = c := by
    rw [← zline]
    change _ = a*(s*x.1+t*y.1) + b*(s*x.2+t*y.2)
    unfold form
    ring
  have sc : s*c + t*c = c := by rw [← add_mul,sum,one_mul]
  have xline : form a b x = c := by
    apply le_antisymm (h.low x hx)
    by_contra! lt
    exact (ne_of_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left lt hs)
      (mul_le_mul_of_nonneg_left (h.low y hy) ht.le))) (comb.trans sc.symm)
  have yline : form a b y = c := by
    apply le_antisymm (h.low y hy)
    by_contra! lt
    exact (ne_of_lt (add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (h.low x hx) hs.le)
      (mul_lt_mul_of_pos_left lt ht))) (comb.trans sc.symm)
  exact ⟨⟨hx,(h.trace x xline).mp hx⟩, ⟨hy,(h.trace y yline).mp hy⟩⟩

/-- A contact point cannot be interior, since a positive displacement
    along the normal is already on the wrong side of the line. -/
private theorem Barrier.excludes (h : Barrier L R a b c) {p : P}
    (hp : p ∈ interior L) (hr : p ∈ R) : False := by
  let line (t : ℝ) : P := (p.1+t*a, p.2+t*b)
  have cont : Continuous line :=
    (continuous_const.add (continuous_id.mul continuous_const)).prod_mk
      (continuous_const.add (continuous_id.mul continuous_const))
  have h0 : (0 : ℝ) ∈ line ⁻¹' interior L := by
    change line 0 ∈ interior L
    simpa [line] using hp
  obtain ⟨l,u,⟨hl,hu⟩,included⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage cont).mem_nhds h0)
  obtain ⟨t,ht,htu⟩ := exists_between hu
  have htL : line t ∈ L := interior_subset (included ⟨lt_trans hl ht, htu⟩)
  have pos : 0 < a^2 + b^2 := by
    rcases h.normal with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have eq : form a b (line t) = form a b p + t*(a^2 + b^2) := by
    unfold form line
    ring
  have lt : form a b p < form a b (line t) := by rw [eq]; exact lt_add_of_pos_right _ (mul_pos ht pos)
  exact (not_lt_of_ge (le_trans (h.low _ htL) (h.high _ hr))) lt

private def rank : Tile → Nat
  | core => 0
  | bottom => 1
  | slant => 2
  | upper => 3
  | lower => 4

set_option maxHeartbeats 4000000 in
private theorem barriers (i j : Tile) (h : rank i < rank j) :
    ∃ a b c, Barrier (cell i) (cell j) a b c := by
  cases i <;> cases j <;> norm_num [rank] at h
  case' core.bottom => refine ⟨0,-1,-2,?_⟩
  case' core.slant => refine ⟨1,1,8,?_⟩
  case' core.upper => refine ⟨-2,1,2,?_⟩
  case' core.lower => refine ⟨-2,-1,-6,?_⟩
  case' bottom.slant => refine ⟨1,2,10,?_⟩
  case' bottom.upper => refine ⟨0,1,3,?_⟩
  case' bottom.lower => refine ⟨-1,1,0,?_⟩
  case' slant.upper => refine ⟨-2,-1,-10,?_⟩
  case' slant.lower => refine ⟨-1,-1,-7,?_⟩
  case' upper.lower => refine ⟨-1,-1,-5,?_⟩
  all_goals
    refine ⟨by norm_num, ?_, ?_, ?_⟩
    · intro p hp
      simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq,form] at hp ⊢
      rcases hp with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
      linarith
    · intro p hp
      simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq,form] at hp ⊢
      rcases hp with ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩
      linarith
    · intro p eq
      simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq,form] at eq ⊢
      constructor <;> rintro ⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩ <;>
        refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩ <;> linarith

private theorem separator (i j : Tile) (ne : i ≠ j) :
    ∃ a b c, Barrier (cell i) (cell j) a b c := by
  have distinct : rank i ≠ rank j := by
    intro eq
    apply ne
    cases i <;> cases j <;> norm_num [rank] at eq ⊢
  rcases lt_or_gt_of_ne distinct with lt | gt
  · exact barriers i j lt
  · obtain ⟨a,b,c,h⟩ := barriers j i gt
    exact ⟨_,_,_,h.flip⟩

theorem contact (i j : Tile) : IsExtreme ℝ (cell i) (cell i ∩ cell j) := by
  by_cases eq : i = j
  · rw [eq,inter_self]
  obtain ⟨_,_,_,h⟩ := separator i j eq
  exact h.face

theorem no_overlap {i j : Tile} (ne : i ≠ j) :
    Disjoint (interior (cell i)) (cell j) := by
  obtain ⟨_,_,_,h⟩ := separator i j ne
  exact Set.disjoint_left.mpr (fun _ hp hr => h.excludes hp hr)

private theorem shared (i j : Tile) (a b : P) (t : P → ℝ)
    (ends : a ∈ cell i ∩ cell j ∧ b ∈ cell i ∩ cell j)
    (parameter : ∀ p ∈ cell i ∩ cell j, 0 ≤ t p ∧ t p ≤ 1 ∧
      (1-t p)*a.1 + t p*b.1 = p.1 ∧ (1-t p)*a.2 + t p*b.2 = p.2) :
    cell i ∩ cell j = segment ℝ a b := by
  refine Set.Subset.antisymm ?_
    (((cell_convex i).inter (cell_convex j)).segment_subset ends.1 ends.2)
  intro p hp
  obtain ⟨lo, hi, first, second⟩ := parameter p hp
  rw [segment_eq_image]
  exact ⟨t p, ⟨lo,hi⟩, Prod.ext first second⟩

set_option maxHeartbeats 3000000 in
/-- The four edges of the inner ring and the four joining edges. -/
theorem shared_edges :
    cell core ∩ cell bottom = segment ℝ (2,2) (6,2) ∧
    cell core ∩ cell slant = segment ℝ (6,2) (2,6) ∧
    cell core ∩ cell upper = segment ℝ (2,6) (1,4) ∧
    cell core ∩ cell lower = segment ℝ (1,4) (2,2) ∧
    cell bottom ∩ cell slant = segment ℝ (10,0) (6,2) ∧
    cell bottom ∩ cell lower = segment ℝ (0,0) (2,2) ∧
    cell slant ∩ cell upper = segment ℝ (0,10) (2,6) ∧
    cell upper ∩ cell lower = segment ℝ (0,5) (1,4) := by
  refine ⟨shared _ _ _ _ (fun p => (p.1-2)/4) ?_ ?_,
    shared _ _ _ _ (fun p => (p.2-2)/4) ?_ ?_,
    shared _ _ _ _ (fun p => 2-p.1) ?_ ?_,
    shared _ _ _ _ (fun p => p.1-1) ?_ ?_,
    shared _ _ _ _ (fun p => p.2/2) ?_ ?_,
    shared _ _ _ _ (fun p => p.1/2) ?_ ?_,
    shared _ _ _ _ (fun p => p.1/2) ?_ ?_,
    shared _ _ _ _ (fun p => p.1) ?_ ?_⟩
  all_goals
    first
    | solve | norm_num [cell,halfPlane]
    | intro p h
      simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq] at h ⊢
      rcases h with ⟨⟨⟨⟨l₁,l₂⟩,l₃⟩,l₄⟩,⟨⟨r₁,r₂⟩,r₃⟩,r₄⟩
      refine ⟨?_,?_,?_,?_⟩ <;> linarith

theorem opposite_pairs :
    Disjoint (cell bottom) (cell upper) ∧ Disjoint (cell slant) (cell lower) := by
  constructor <;> apply Set.disjoint_left.mpr <;> intro p h k <;>
    simp only [cell,halfPlane,mem_inter_iff,mem_setOf_eq] at h k <;>
    rcases h with ⟨⟨⟨l₁,l₂⟩,l₃⟩,l₄⟩ <;>
    rcases k with ⟨⟨⟨r₁,r₂⟩,r₃⟩,r₄⟩ <;> linarith

#print axioms strict_turns
#print axioms cell_convex
#print axioms cell_closed
#print axioms cell_hull
#print axioms triangle_hull
#print axioms coverage
#print axioms contact
#print axioms no_overlap
#print axioms shared_edges
#print axioms opposite_pairs

end
end PolyHex.Template
