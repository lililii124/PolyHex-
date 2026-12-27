import TileData

/-!
# Integer convex combination certificates

Checking the unnormalized integer coordinates avoids division during
evaluation. The soundness result applies at every common real scale,
including the degenerate case of denominator zero.
-/
namespace PolyHex.TileCert
open Set Cubical
open Turns (Point)

def weighted : List Point → List ℕ → Point
  | p :: ps, n :: ns => Turns.add (Turns.scale n p) (weighted ps ns)
  | _, _ => ⟨0,0,0⟩

def blended (pts : List Point) (x : Point) (weights : List ℕ) : Bool :=
  pts.length == weights.length && decide (0 < weights.sum) &&
    same (weighted pts weights) (Turns.scale weights.sum x)

private theorem add_real (p q : Point) (k : ℤ) :
    (Turns.add p q).real k = p.real k + q.real k := by
  funext j
  fin_cases j <;> simp [Turns.add,Point.real,add_div]

private theorem scale_real (n : ℕ) (p : Point) (k : ℤ) :
    (Turns.scale n p).real k = (n : ℝ) • p.real k := by
  funext j
  fin_cases j <;> simp [Turns.scale,Point.real,mul_div_assoc]

private theorem combine {C : Set X} (cv : Convex ℝ C) {p q : X}
    (hp : p ∈ C) (hq : q ∈ C) (n m : ℕ) :
    ∃ y ∈ C, (n : ℝ) • p + (m : ℝ) • q = ((n + m : ℕ) : ℝ) • y := by
  by_cases zero : n + m = 0
  · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp zero
    exact ⟨p,hp,by simp⟩
  let s : ℝ := (n + m : ℕ)
  have pos : 0 < s := Nat.cast_pos.mpr (Nat.pos_of_ne_zero zero)
  have total : n / s + m / s = 1 := by
    rw [← add_div,← Nat.cast_add]
    exact div_self pos.ne'
  have hn : 0 ≤ (n : ℝ) / s := div_nonneg (Nat.cast_nonneg n) pos.le
  have hm : 0 ≤ (m : ℝ) / s := div_nonneg (Nat.cast_nonneg m) pos.le
  refine ⟨_,cv hp hq hn hm total,?_⟩
  change _ = s • _
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne']

private theorem weighted_mem {C : Set X} (cv : Convex ℝ C) (ne : C.Nonempty)
    (k : ℤ) {pts : List Point} {ws : List ℕ} (sz : pts.length = ws.length)
    (sub : ∀ p ∈ pts, p.real k ∈ C) :
    ∃ y ∈ C, (weighted pts ws).real k = (ws.sum : ℝ) • y := by
  induction pts generalizing ws with
  | nil =>
    cases ws with
    | nil =>
      obtain ⟨y,hy⟩ := ne
      refine ⟨y,hy,?_⟩
      funext j
      fin_cases j <;> simp [weighted,Point.real]
    | cons _ _ => simp at sz
  | cons p ps ih =>
    cases ws with
    | nil => simp at sz
    | cons n ns =>
      obtain ⟨q,hq,eq⟩ := ih (ws:=ns) (Nat.succ.inj sz)
        (fun x hx => sub x (List.mem_cons_of_mem _ hx))
      rw [weighted,add_real,scale_real,eq,List.sum_cons]
      exact combine cv (sub p (List.mem_cons_self _ _)) hq n ns.sum

theorem blended_sound {pts : List Point} {x : Point} {weights : List ℕ}
    (h : blended pts x weights = true) (k : ℤ) :
    x.real k ∈ convexHull ℝ ((fun p : Point => p.real k) '' {y | y ∈ pts}) := by
  simp only [blended,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,same_iff] at h
  obtain ⟨⟨sz,pos⟩,eq⟩ := h
  let C := convexHull ℝ ((fun p : Point => p.real k) '' {y | y ∈ pts})
  have sub : ∀ p ∈ pts, p.real k ∈ C := fun p hp => subset_convexHull ℝ _ ⟨p,hp,rfl⟩
  have ne : C.Nonempty := by
    have live : pts ≠ [] := by
      rintro rfl
      have e : weights = [] := by simpa using sz.symm
      simp [e] at pos
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil pts live
    exact ⟨_,sub p hp⟩
  obtain ⟨y,hy,mass⟩ := weighted_mem (convex_convexHull ℝ _) ne k sz sub
  rw [eq,scale_real] at mass
  have nz : (weights.sum : ℝ) ≠ 0 := (Nat.cast_pos.mpr pos).ne'
  exact (smul_right_injective X nz mass).symm ▸ hy

#print axioms weighted
#print axioms blended
#print axioms blended_sound
end PolyHex.TileCert
