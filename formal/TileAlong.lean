import Along
import TilePack

/-!
# One-sided face contact with a removed group

The chosen temporary group will be one frustum. A point of contact
belongs to some member of the group. Testing a segment through this
point in that single pair of tetrahedra is sufficient.
-/
namespace PolyHex.TileCert
open Set Cubical Prescribed
open Turns (Point)

theorem retain_along {ts cs group : List Block} {k : ℤ} {P U H : Set X}
    (m : Mesh (ts ++ cs) k) (h : Pairs (ts ++ cs))
    (cover : support (ts ++ cs) k = P) (tmp : support cs k = U)
    (sub : ∀ a ∈ group, a ∈ cs) (eq : support group k = H) :
    (retain m h cover tmp).Along H := by
  subst H
  intro i
  let a : Elem (ts ++ cs) := ⟨(slot ts i).val,List.mem_append.mpr (Or.inl (slot ts i).property)⟩
  refine ⟨inter_subset_left,?_⟩
  rintro x hx y hy z ⟨hz,hit⟩ seg
  obtain ⟨j,hj⟩ := mem_iUnion.mp hit
  let b : Elem (ts ++ cs) := ⟨j.val,List.mem_append.mpr (Or.inr (sub j.val j.property))⟩
  obtain ⟨l,r⟩ := (m.meet a b).2 hx hy ⟨hz,hj⟩ seg
  exact ⟨⟨hx,mem_iUnion.mpr ⟨j,l.2⟩⟩,⟨hy,mem_iUnion.mpr ⟨j,r.2⟩⟩⟩

#print axioms retain_along
end PolyHex.TileCert
