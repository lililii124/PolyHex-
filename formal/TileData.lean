import TetRank
import PlaneCheck

/-!
# Integer data for a tetrahedron certificate

The scale is common to all cells in a template. All checks concern
actual points. Repeated or aliased vertex labels cannot be used to
manufacture geometric incidences.
-/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

structure Block where
  a : Point
  b : Point
  c : Point
  d : Point

def same (p q : Point) : Bool := p.x == q.x && p.y == q.y && p.z == q.z

theorem same_iff (p q : Point) : same p q = true ↔ p = q := by
  cases p
  cases q
  simp [same,and_assoc]

namespace Block
variable (w : Block)

def get : Fin 4 → Point := ![w.a,w.b,w.c,w.d]

noncomputable def real (k : ℤ) : Fin 4 → X :=
  ![w.a.real k,w.b.real k,w.c.real k,w.d.real k]

theorem at_get (k : ℤ) (i : Fin 4) : w.real k i = (w.get i).real k := by
  fin_cases i <;> rfl

def all (f : Point → Bool) : Bool := f w.a && f w.b && f w.c && f w.d

def any (f : Point → Bool) : Bool := f w.a || f w.b || f w.c || f w.d

def has (x : Point) := w.any (same x)

theorem all_iff (f : Point → Bool) : w.all f = true ↔ ∀ i, f (w.get i) = true := by
  simp only [all,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩ i
    fin_cases i
    · exact a
    · exact b
    · exact c
    · exact d
  · intro h
    exact ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

theorem any_iff (f : Point → Bool) : w.any f = true ↔ ∃ i, f (w.get i) = true := by
  simp only [any,Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

theorem has_iff (x : Point) : w.has x = true ↔ ∃ i, w.get i = x := by
  rw [has,any_iff]
  exact exists_congr (fun i => (same_iff _ _).trans eq_comm)

theorem has_mem {x : Point} (h : w.has x = true) (k : ℤ) :
    x.real k ∈ range (w.real k) := by
  obtain ⟨i,rfl⟩ := (w.has_iff x).mp h
  exact ⟨i,w.at_get k i⟩

def good : Bool := decide (0 < Turns.volume w.a w.b w.c w.d)

theorem rank {k : ℤ} (hk : 0 < k) (h : w.good = true) : AffineIndependent ℝ (w.real k) :=
  Turns.tet_rank hk (of_decide_eq_true h)

#print axioms get
#print axioms real
#print axioms at_get
#print axioms all_iff
#print axioms any_iff
#print axioms has_iff
#print axioms has_mem
#print axioms rank
end Block

structure Plane where
  n : Point
  offset : ℤ

namespace Plane
variable (L : Plane)

def value (p : Point) := HexSupport.Integer.dot L.n p - L.offset
noncomputable def cut := HexSupport.Integer.cut L.n
noncomputable def rhs (k : ℤ) := (L.offset : ℝ) / k

theorem diff (x : Point) (k : ℤ) :
    L.cut (x.real k) - L.rhs k = (L.value x : ℝ) / k := by
  rw [cut,rhs,HexSupport.Integer.cut_real,value,Int.cast_sub,sub_div]

theorem lt {x : Point} {k : ℤ} (hk : 0 < k) (h : L.value x < 0) :
    L.cut (x.real k) < L.rhs k := by
  rw [← sub_neg,L.diff]
  exact div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr h) (Int.cast_pos.mpr hk)

theorem gt {x : Point} {k : ℤ} (hk : 0 < k) (h : 0 < L.value x) :
    L.rhs k < L.cut (x.real k) := by
  rw [← sub_pos,L.diff]
  exact div_pos (Int.cast_pos.mpr h) (Int.cast_pos.mpr hk)

theorem zero {x : Point} {k : ℤ} (h : L.value x = 0) :
    L.cut (x.real k) = L.rhs k := by
  rw [← sub_eq_zero,L.diff,h,Int.cast_zero,zero_div]

def split (a b : Block) : Bool :=
  a.all (fun x => decide (L.value x < 0) || (decide (L.value x = 0) && b.has x)) &&
  b.all (fun x => decide (0 < L.value x) || (decide (L.value x = 0) && a.has x)) &&
  a.any (fun x => decide (L.value x < 0))

#print axioms value
#print axioms diff
#print axioms lt
#print axioms gt
#print axioms zero
#print axioms split
end Plane
#print axioms same_iff
end PolyHex.TileCert
