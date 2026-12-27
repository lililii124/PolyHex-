import CenterFill

/-!
# The parent of each prescribed base is unique

The temporary diagonal midpoint is absent from every leftover
tetrahedron, hence from each of its children. Its incidence with
the outer boundary identifies the unique unsplit pyramid.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)
  (split : p.Leftover → Prop)

theorem piece_diag_owner (f : Fin F) (i : p.Part split)
    (hit : Q.diagPoint diag f ∈ p.piece split i) :
    i = p.part split (.inl f) 0 := by
  have old := p.piece_sub split i hit
  have parent : i.val.1 = .inl f := by
    cases e : i.val.1 with
    | inl g =>
      rw [e] at old
      exact congrArg Sum.inl (Q.diag_unique diag f g
        ((p.frontier_eq (mem_univ g)).subset ⟨old,Q.diag_frontier diag f⟩))
    | inr j =>
      rw [e] at old
      exact (p.no_diag f j.val j.property old).elim
  have zero : i.val.2 = 0 := i.property.resolve_left (by rw [parent]; exact id)
  exact (p.part_restore split i).symm.trans (by rw [parent,zero])

theorem piece_base_iff (f : Fin F) (i : p.Part split) :
    (Q.quad f).body ⊆ p.piece split i ↔ i = p.part split (.inl f) 0 := by
  refine ⟨fun a => p.piece_diag_owner split f i (a (Q.diag_body diag f)),?_⟩
  rintro rfl
  rw [p.peak_piece]
  exact peak_base _ _

theorem piece_base_unique (f : Fin F) (i j : p.Part split)
    (a : (Q.quad f).body ⊆ p.piece split i) (b : (Q.quad f).body ⊆ p.piece split j) :
    i = j :=
  ((p.piece_base_iff split f i).mp a).trans ((p.piece_base_iff split f j).mp b).symm

#print axioms piece_diag_owner
#print axioms piece_base_iff
#print axioms piece_base_unique

end PolyHex.Prescribed.Peaks
