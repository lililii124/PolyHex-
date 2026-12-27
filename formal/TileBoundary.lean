import TileTrace

/-! Certificates linking every listed triangle to an exposed retained facet. -/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

variable {pts : List Point} {ts cs : List Block} {tri : List Point} {D : List (List Point)}

def Exposed (pts : List Point) (ts cs : List Block) (D : List (List Point)) :=
  ∀ u ∈ D, Border pts ts cs u

theorem exposedNil : Exposed pts ts cs [] := by
  intro t h
  simp at h

theorem exposedOuter (a : Block) (j : ℕ) (i : Fin 4) (L : Plane)
    (mem : ts[j]? = some a) (face : onFace a i tri = true)
    (test : checkFace pts a i (some L) a = true) (tail : Exposed pts ts cs D) :
    Exposed pts ts cs (tri::D) := by
  intro t h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨a,List.getElem?_mem mem,i,face,Or.inl ⟨L,test⟩⟩
  · exact tail _ h

theorem exposedInner (a : Block) (j : ℕ) (i : Fin 4) (b : Block) (l : ℕ)
    (mem : ts[j]? = some a) (face : onFace a i tri = true)
    (temp : cs[l]? = some b) (test : checkFace pts a i none b = true)
    (tail : Exposed pts ts cs D) : Exposed pts ts cs (tri::D) := by
  intro t h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨a,List.getElem?_mem mem,i,face,Or.inr ⟨b,List.getElem?_mem temp,test⟩⟩
  · exact tail _ h

theorem boundary_eq {k : ℤ} (hk : 0 < k) (m : Mesh (ts ++ cs) k) (pairs : Pairs (ts ++ cs))
    (cover : support (ts ++ cs) k = hull pts k)
    (exposed : Exposed pts ts cs D) (linked : Linked ts D ts) :
    frontier (support ts k) = ⋃₀ traces D k := by
  rw [union_traces]
  refine Subset.antisymm (linked.upper m.left) ?_
  exact iUnion₂_subset fun tri h => ((exposed tri h).sound hk m pairs cover).1

#print axioms Exposed
#print axioms exposedNil
#print axioms exposedOuter
#print axioms exposedInner
#print axioms boundary_eq
end PolyHex.TileCert
