import TileSplit

/-!
# Pair certificates indexed by suffixes of a list

A row of separating planes certifies a cell against every later cell.
Kernel reduction verifies only the signs. The soundness proof is
uniform in the number of cells and the size of the integer coordinates.
-/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

def row (a : Block) : List Block → List Plane → Bool
  | [], [] => true
  | b::bs, L::ls => L.split a b && row a bs ls
  | _, _ => false

def Separated (a b : Block) : Prop :=
  ∃ L : Plane, L.split a b = true ∨ L.split b a = true

theorem row_sound {a : Block} {bs : List Block} {ls : List Plane}
    (h : row a bs ls = true) {b : Block} (m : b ∈ bs) : Separated a b := by
  induction bs generalizing ls with
  | nil => simp at m
  | cons d ds ih =>
    cases ls with
    | nil => simp [row] at h
    | cons L ls =>
      rw [row,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨L,Or.inl h.1⟩
      · exact ih h.2 m

def Pairs (bs : List Block) := bs.Pairwise Separated

theorem pairs_nil : Pairs [] := List.Pairwise.nil

theorem pairs_cons {a : Block} {bs : List Block} (ls : List Plane)
    (h : row a bs ls = true) (t : Pairs bs) : Pairs (a::bs) :=
  List.Pairwise.cons (fun _ m => row_sound h m) t

theorem Pairs.split {bs : List Block} (h : Pairs bs) {a b : Block}
    (ma : a ∈ bs) (mb : b ∈ bs) (ne : a ≠ b) : Separated a b := by
  induction bs with
  | nil => simp at ma
  | cons d ds ih =>
    obtain ⟨one,rest⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ma with rfl|ma <;> rcases List.mem_cons.mp mb with e|mb
    · exact (ne e.symm).elim
    · exact one _ mb
    · subst b
      obtain ⟨L,hL⟩ := one _ ma
      exact ⟨L,hL.symm⟩
    · exact ih rest ma mb

theorem Separated.sound {a b : Block} {k : ℤ} (sep : Separated a b) (hk : 0 < k) :
    IsExtreme ℝ (Tet (a.real k)) (Tet (a.real k) ∩ Tet (b.real k)) ∧
      Tet (a.real k) ≠ Tet (b.real k) := by
  obtain ⟨L,h|h⟩ := sep
  · obtain ⟨c,_,n⟩ := L.split_sound hk h
    exact ⟨c,n⟩
  · obtain ⟨_,c,n⟩ := L.split_sound hk h
    exact ⟨c,n.symm⟩

#print axioms row
#print axioms row_sound
#print axioms pairs_nil
#print axioms pairs_cons
#print axioms Pairs.split
#print axioms Separated.sound
end PolyHex.TileCert
