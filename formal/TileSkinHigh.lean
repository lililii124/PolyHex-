import TileSkinLow
import TetSkin

/-!
# Certifying that the listed triangles cover the mesh boundary

The Boolean flag on each face chooses the list in which to look up
its witness. A boundary witness names a triangle with exactly the
face's hull. An internal witness names a distinct tetrahedron containing
the face. Both checks reject out-of-range indices.
-/
namespace PolyHex.TileCert
open Set Prescribed
open Cubical (X)
open Turns (Point)

noncomputable def surface (D : List (List Point)) (k : ℤ) : Set X :=
  ⋃ tri ∈ D, hull tri k

theorem surface_closed (D : List (List Point)) (k : ℤ) : IsClosed (surface D k) :=
  D.finite_toSet.isClosed_biUnion (fun tri _ =>
    (tri.finite_toSet.image (fun p : Point => p.real k)).isClosed_convexHull)

def links (ts : List Block) (D : List (List Point)) (a : Block)
    (r : Fin 4 → Bool × ℕ) : Bool :=
  (List.finRange 4).all fun i =>
    if (r i).1 then (D[(r i).2]?.map (onFace a i)).getD false
    else (ts[(r i).2]?.map (checkFace [] a i none)).getD false

def Linked (ts : List Block) (D : List (List Point)) (xs : List Block) : Prop :=
  ∀ a ∈ xs, ∃ r, links ts D a r = true

variable {ts : List Block} {D : List (List Point)}

theorem linkCons {xs : List Block} {a : Block} (r : Fin 4 → Bool × ℕ)
    (h : links ts D a r = true) (t : Linked ts D xs) : Linked ts D (a :: xs) := by
  intro b hb
  rcases List.mem_cons.mp hb with rfl|m
  · exact ⟨r,h⟩
  · exact t b m

theorem linkNil : Linked ts D [] := by
  intro a ha
  simp at ha

private theorem checked_entry {α : Type} {xs : List α} {n : ℕ} {f : α → Bool}
    (ok : (xs[n]?.map f).getD false = true) : ∃ x ∈ xs, f x = true := by
  cases eq : xs[n]? with
  | none => simp [eq] at ok
  | some x =>
    rw [eq] at ok
    exact ⟨x,List.getElem?_mem eq,ok⟩

theorem Linked.upper {k : ℤ} (l : Linked ts D ts) (m : Mesh ts k) :
    frontier (support ts k) ⊆ surface D k := by
  refine tet_skin (fun i : Elem ts => i.val.real k) (surface_closed D k)
    m.rank m.meet m.unique ?_
  intro i j
  obtain ⟨r,ok⟩ := l _ i.property
  unfold links at ok
  have test := List.all_eq_true.mp ok j (List.mem_finRange j)
  split at test
  · obtain ⟨tri,mem,h⟩ := checked_entry test
    left
    rw [← onFace_eq h k]
    exact fun _ hx => mem_iUnion₂.mpr ⟨tri,mem,hx⟩
  · obtain ⟨b,mem,h⟩ := checked_entry test
    obtain ⟨ne,sub⟩ := adjacent_face h k
    exact Or.inr ⟨⟨b,mem⟩,fun eq => ne (congrArg Subtype.val eq),sub⟩

#print axioms surface
#print axioms surface_closed
#print axioms links
#print axioms Linked
#print axioms linkCons
#print axioms linkNil
#print axioms Linked.upper
end PolyHex.TileCert
