import TileTrim
import TileSeal

/-!
# Certifying triangles on the boundary after removing temporary cells

The integer test compares vertex sets in both directions. A retained
face is exposed when it lies on the parent boundary or belongs to a
temporary tetrahedron. The frontier formula for the closed remainder
covers both kinds of contact.
-/
namespace PolyHex.TileCert
open Set Prescribed
open Turns (Point)

def onFace (a : Block) (i : Fin 4) (tri : List Point) : Bool :=
  let js := (List.finRange 4).filter (fun j => decide (j ≠ i))
  tri.all (fun p => js.any (fun j => same (a.get j) p)) &&
    js.all (fun j => tri.any (same (a.get j)))

theorem onFace_iff {a : Block} {i : Fin 4} {tri : List Point} :
    onFace a i tri = true ↔ ∀ p, p ∈ tri ↔ ∃ j, j ≠ i ∧ a.get j = p := by
  simp only [onFace,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,
    List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq,same_iff]
  constructor
  · rintro ⟨f,g⟩ p
    refine ⟨f p,?_⟩
    rintro ⟨j,ne,rfl⟩
    obtain ⟨q,hq,e⟩ := g j ne
    exact e.symm ▸ hq
  · intro h
    exact ⟨fun p => (h p).mp,fun j ne => ⟨a.get j,(h _).mpr ⟨j,ne,rfl⟩,rfl⟩⟩

theorem onFace_eq {a : Block} {i : Fin 4} {tri : List Point}
    (h : onFace a i tri = true) (k : ℤ) : hull tri k = opposite (a.real k) i := by
  apply congrArg (convexHull ℝ)
  apply Subset.antisymm
  · rintro _ ⟨p,hp,rfl⟩
    obtain ⟨j,ne,rfl⟩ := (onFace_iff.mp h p).mp hp
    exact ⟨j,⟨mem_univ _,ne⟩,a.at_get k j⟩
  · rintro _ ⟨j,⟨_,ne⟩,rfl⟩
    exact ⟨a.get j,(onFace_iff.mp h _).mpr ⟨j,ne,rfl⟩,(a.at_get k j).symm⟩

def Border (pts : List Point) (ts cs : List Block) (tri : List Point) : Prop :=
  ∃ a ∈ ts, ∃ i : Fin 4, onFace a i tri = true ∧
    ((∃ L : Plane, checkFace pts a i (some L) a = true) ∨
      ∃ b ∈ cs, checkFace pts a i none b = true)

private theorem block_sub {ts : List Block} {a : Block} (ha : a ∈ ts) (k : ℤ) :
    Tet (a.real k) ⊆ support ts k :=
  subset_iUnion (fun i : Elem ts => Tet (i.val.real k)) ⟨a,ha⟩

theorem Border.sound {pts ts cs tri k} (w : Border pts ts cs tri) (hk : 0 < k)
    (m : Mesh (ts ++ cs) k) (pairs : Pairs (ts ++ cs))
    (cover : support (ts ++ cs) k = hull pts k) :
    hull tri k ⊆ frontier (support ts k) ∧
      ∃ a ∈ ts, ∃ i, hull tri k = opposite (a.real k) i := by
  obtain ⟨a,ha,i,face,contact⟩ := w
  have eq := onFace_eq face k
  refine ⟨?_,a,ha,i,eq⟩
  have rest : Residue.rest (hull pts k) (support cs k) = support ts k :=
    (crop m pairs cover rfl).2
  have closed : IsClosed (hull pts k) := by
    rw [← cover]
    exact isClosed_iUnion_of_finite (fun j : Elem (ts ++ cs) =>
      (finite_range (j.val.real k)).isCompact_convexHull.isClosed)
  have reg : closure (interior (support cs k)) = support cs k :=
    Residue.regular_union (fun j : Elem cs => Tet (j.val.real k))
      (fun _ => (finite_range _).isCompact_convexHull.isClosed)
      (fun _ => convex_convexHull ℝ _)
      (fun j => ⟨_,CenterSplit.center_mem (m.right.rank j)⟩)
  have boundary := Residue.frontier_eq closed reg
  rw [rest] at boundary
  rw [boundary,eq]
  have kept : opposite (a.real k) i ⊆ support ts k :=
    (convexHull_mono (image_subset_range _ _)).trans (block_sub ha k)
  rcases contact with ⟨L,hL⟩ | ⟨b,hb,adj⟩
  · have inside : Tet (a.real k) ⊆ hull pts k := by
      rw [← cover,support_append]
      exact (block_sub ha k).trans subset_union_left
    exact (subset_inter kept (boundary_face hk inside hL)).trans subset_union_left
  · have temp := (adjacent_face adj k).2.trans (block_sub hb k)
    exact (subset_inter kept temp).trans subset_union_right

#print axioms onFace
#print axioms onFace_iff
#print axioms onFace_eq
#print axioms Border
#print axioms Border.sound

end PolyHex.TileCert
