import TurnsReal
import PlaneCheck

/-!
# From integer oriented volumes to real tetrahedra

Pair a dependence of the three edge vectors with the normal to each
opposite pair. Each pairing leaves a single coefficient times the same
integer determinant divided by the positive coordinate denominator.
-/
namespace PolyHex.Turns
open HexSupport.Integer

def volume (a b c d : Point) : ℤ := det (sub b a) (sub c a) (sub d a)

private theorem rotate_det (u v w : Point) : det v w u = det u v w := by
  unfold det
  ring

private theorem sub_real (b a : Point) (k : ℤ) :
    (sub b a).real k = b.real k - a.real k := by
  funext i
  fin_cases i <;> simp [sub,Point.real,sub_div]

private theorem first_zero {u v w : Point} {s t r : ℝ} {k : ℤ}
    (hk : 0 < k) (h : 0 < det u v w)
    (eq : s • u.real k + t • v.real k + r • w.real k = 0) : s = 0 := by
  have a : dot (cross v w) u = det u v w := by unfold dot cross det; ring
  have b : dot (cross v w) v = 0 := by unfold dot cross; ring
  have c : dot (cross v w) w = 0 := by unfold dot cross; ring
  have pairing := congrArg (cut (cross v w)) eq
  simp only [map_add,map_smul,map_zero,cut_real,a,b,c,Int.cast_zero,zero_div,
    smul_eq_mul,mul_zero,add_zero] at pairing
  exact (mul_eq_zero.mp pairing).resolve_right
    (div_pos (Int.cast_pos.mpr h) (Int.cast_pos.mpr hk)).ne'

theorem tet_rank {a b c d : Point} {k : ℤ} (hk : 0 < k) (h : 0 < volume a b c d) :
    AffineIndependent ℝ ![a.real k,b.real k,c.real k,d.real k] := by
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro w mass eq
  rw [Finset.weightedVSub_eq_linear_combination _ mass,Fin.sum_univ_four] at eq
  change w 0 • a.real k + w 1 • b.real k + w 2 • c.real k + w 3 • d.real k = 0 at eq
  rw [Fin.sum_univ_four] at mass
  have edges : w 1 • (sub b a).real k + w 2 • (sub c a).real k +
      w 3 • (sub d a).real k = 0 := by
    have zero := congrArg (fun s : ℝ => s • a.real k) mass
    simp only [add_smul,zero_smul] at zero
    rw [sub_real,sub_real,sub_real,smul_sub,smul_sub,smul_sub]
    calc
      _ = (w 0 • a.real k + w 1 • b.real k + w 2 • c.real k + w 3 • d.real k) -
          (w 0 • a.real k + w 1 • a.real k + w 2 • a.real k + w 3 • a.real k) := by abel
      _ = 0 := by rw [eq,zero,sub_zero]
  unfold volume at h
  have h₁ := first_zero hk h edges
  have h₂ := first_zero hk (show 0 < det (sub c a) (sub d a) (sub b a) by
    rw [rotate_det (sub b a)]; exact h)
    (s := w 2) (t := w 3) (r := w 1) (by rw [← edges]; abel)
  have h₃ := first_zero hk (show 0 < det (sub d a) (sub b a) (sub c a) by
    rw [← rotate_det (sub d a)]; exact h)
    (s := w 3) (t := w 1) (r := w 2) (by rw [← edges]; abel)
  rw [h₁,h₂,h₃,add_zero,add_zero,add_zero] at mass
  intro i
  fin_cases i
  · exact mass
  · exact h₁
  · exact h₂
  · exact h₃

#print axioms volume
#print axioms tet_rank

end PolyHex.Turns
