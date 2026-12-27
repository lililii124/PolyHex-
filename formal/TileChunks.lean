import TilePairs

/-! Small groups of planes keep reduction of long lists inexpensive. -/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

def Apart (a : Block) (bs : List Block) := ∀ b ∈ bs, Separated a b

theorem start {a : Block} : Apart a [] := by simp [Apart]

theorem prepend {a : Block} (bs : List Block) {cs : List Block} (ls : List Plane)
    (h : row a bs ls = true) (t : Apart a cs) : Apart a (bs ++ cs) := by
  intro b mem
  rcases List.mem_append.mp mem with l|r
  · exact row_sound h l
  · exact t b r

theorem cons_apart {a : Block} {bs : List Block} (h : Apart a bs) (t : Pairs bs) :
    Pairs (a::bs) := List.Pairwise.cons h t

#print axioms start
#print axioms prepend
#print axioms cons_apart
end PolyHex.TileCert
