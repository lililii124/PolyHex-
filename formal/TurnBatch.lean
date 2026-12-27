import PassageBatch
import TurnAssembly

/-!
# Pyramid turns as batches in the selected partition

Either turn gives four full cells. The base remains the prescribed
quadrilateral and the final face is the designated tile of the
unique selected neighbor.
-/
namespace PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
open Set Cubical
noncomputable section

variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} {p : Peaks r univ z} {s : Q.Selection}
  {R : p.Retained s} {M : R.RouteMarks} {A : R.RouteFrames} (O : M.Openings A)
  {f : Fin F} (T : M.TurnChart A f)

theorem turn_base (b : Bool) :
    Facet (T.hex b 0).cell.body (Q.quad f).body := by
  rw [← T.first_face b]
  exact (T.hex b 0).facet 4

theorem turn_portal (b : Bool) :
    Facet (T.hex b 3).cell.body ((O.outside (R.leaf f)).tile none) := by
  change Facet _ (O.outside (R.leaf f)).cap
  rw [← T.last_opening O b]
  exact (T.hex b 3).facet 5

theorem turn_contact (b : Bool) (k : Fin 4) :
    O.Contact (R.owner (R.leaf f)) (T.hex b k) := by
  by_cases first : k = 0
  · subst k
    exact Or.inl ⟨f,rfl,T.start_trace b,turn_base T b⟩
  right
  intro x hx
  by_cases last : k = 3
  · subst k
    have hit := (T.finish_trace b).subset hx
    refine ⟨_,(O.outside (R.leaf f)).tile,Or.inl ⟨R.leaf f,rfl,rfl,rfl⟩,?_,
      O.turn_portal T b⟩
    exact (T.finish_match O).1.subset hit
  exact (hx.2.2 (T.inside b k first last hx.1)).elim

def turnBatch (b : Bool) : O.Batch (R.owner (R.leaf f)) where
  size := 4
  hex := T.hex b
  small := le_rfl
  inside := T.contained b
  distinct := T.distinct b
  meet := T.meet b
  contact := O.turn_contact T b
  base := by
    intro g h
    have eq : g = f := Sum.inl.inj (R.same_source h)
    subst g
    exact ⟨0,turn_base T b⟩
  portal := by
    intro v h
    rw [(R.leaf_step f v).mp h]
    exact ⟨3,(O.outside (R.leaf f)).tile,Or.inl ⟨R.leaf f,rfl,rfl,rfl⟩,O.turn_portal T b⟩
  used := fun _ => ⟨R.leaf f,rfl⟩

theorem turnBatch_size (b : Bool) : (O.turnBatch T b).size = 4 := rfl

theorem turnBatch_hex (b : Bool) (k : Fin 4) : (O.turnBatch T b).hex k = T.hex b k := rfl

theorem turn_batch (f : Fin F) (b : Bool) :
    ∃ B : O.Batch (R.owner (R.leaf f)), B.size = 4 := by
  obtain ⟨T⟩ := M.turn_chart A f
  exact ⟨O.turnBatch T b,rfl⟩

#print axioms turn_base
#print axioms turn_portal
#print axioms turn_contact
#print axioms turnBatch
#print axioms turnBatch_size
#print axioms turnBatch_hex
#print axioms turn_batch

end
end PolyHex.Prescribed.Peaks.Retained.RouteMarks.Openings
