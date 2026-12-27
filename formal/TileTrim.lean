import TileMesh
import TrimTets

/-!
# Removing the temporary blocks of a certified mesh

A separation certificate excludes repetitions even at different positions
of the list. The retained and temporary families can therefore make
boundary contact without any retained interior meeting a temporary cell.
-/
namespace PolyHex.TileCert
open Set Prescribed
open Cubical (X)

theorem support_append (ts cs : List Block) (k : ℤ) :
    support (ts ++ cs) k = support ts k ∪ support cs k := by
  ext x
  simp only [support, mem_iUnion, Subtype.exists, List.mem_append, mem_union,
    exists_prop, or_and_right, exists_or]

theorem Pairs.nodup {ts : List Block} (h : Pairs ts) : ts.Nodup := by
  change List.Pairwise Separated ts at h
  refine h.imp ?_
  intro a b sep eq
  subst b
  exact (sep.sound (k := 1) (by decide)).2 rfl

theorem Mesh.left {l r : List Block} {k : ℤ} (m : Mesh (l ++ r) k) : Mesh l k :=
  m.restrict (fun _ ha => List.mem_append.mpr (Or.inl ha))

theorem Mesh.right {l r : List Block} {k : ℤ} (m : Mesh (l ++ r) k) : Mesh r k :=
  m.restrict (fun _ ha => List.mem_append.mpr (Or.inr ha))

theorem crop {ts cs : List Block} {k : ℤ} {P U : Set X}
    (m : Mesh (ts ++ cs) k) (h : Pairs (ts ++ cs))
    (cover : support (ts ++ cs) k = P) (tmp : support cs k = U) :
    Mesh ts k ∧ closure (interior P \ U) = support ts k := by
  rw [support_append, tmp] at cover
  refine ⟨m.left, trim_tets (P := P) (U := U) (I := Elem ts) (J := Elem cs)
    (a := fun i : Elem ts => i.val.real k)
    (c := fun j : Elem cs => j.val.real k) m.left.rank cover.symm tmp.symm ?_⟩
  intro i j
  let x : Elem (ts ++ cs) := ⟨i.val, List.mem_append.mpr (Or.inl i.property)⟩
  let y : Elem (ts ++ cs) := ⟨j.val, List.mem_append.mpr (Or.inr j.property)⟩
  have ne : x ≠ y := by
    intro eq
    have same : i.val = j.val := congrArg (fun a : Elem (ts ++ cs) => a.val) eq
    exact List.disjoint_of_nodup_append h.nodup i.property (same.symm ▸ j.property)
  exact tet_mesh_disjoint (L := Elem (ts ++ cs)) (i := x) (j := y)
    (w := fun b : Elem (ts ++ cs) => b.val.real k) m.meet m.unique ne

#print axioms support_append
#print axioms Pairs.nodup
#print axioms Mesh.left
#print axioms Mesh.right
#print axioms crop
end PolyHex.TileCert
