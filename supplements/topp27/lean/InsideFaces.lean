import ToppOwners
import ToppDual
import IncidentCells
import PanelAlgebra

namespace PolyHex.Topp
open Cubical Prescribed Set
open scoped Classical
noncomputable section

variable {K : Set X} {n F q : ℕ} {Q : Grid K F q} {δ : Fin F → Bool}
    (r : Compatible Q δ n)

abbrev cell (i : Fin n) := Tet (r.vertices i)

def panels : Set (Set X) := {S | (∃ i, Facet (cell r i) S) ∧ ¬ S ⊆ frontier K}
abbrev Panel := ↥(panels r)

instance finitePanel : Fintype (Panel r) :=
  (show (panels r).Finite from (finite_range r.slot).subset
    (fun _ h => (r.slots_iff _).mpr h.1)).fintype

namespace Panel
variable {r}
def left (e : Panel r) := (r.two_owners e.property.1 e.property.2).choose
def right (e : Panel r) := (r.two_owners e.property.1 e.property.2).choose_spec.choose
theorem ne (e : Panel r) : e.left ≠ e.right :=
  (r.two_owners e.property.1 e.property.2).choose_spec.choose_spec.1
theorem sides (e : Panel r) : cell r e.left ∩ cell r e.right = e.val :=
  (r.two_owners e.property.1 e.property.2).choose_spec.choose_spec.2.1
theorem owners (e : Panel r) (i : Fin n) :
    Facet (cell r i) e.val ↔ i = e.left ∨ i = e.right :=
  (r.two_owners e.property.1 e.property.2).choose_spec.choose_spec.2.2 i
theorem at_left (e : Panel r) : Facet (cell r e.left) e.val :=
  (e.owners _).mpr (Or.inl rfl)
theorem at_right (e : Panel r) : Facet (cell r e.right) e.val :=
  (e.owners _).mpr (Or.inr rfl)

def Adj (i j : Fin n) : Prop := ∃ e : Panel r, e.left = i ∧ e.right = j
def jump (z : Panel r → F2) (i j : Fin n) : F2 :=
  if h : @Adj K n F q Q δ r i j then z h.choose else 0

theorem jump_eq (z : Panel r → F2) (e : Panel r) : jump z e.left e.right = z e := by
  have h : Adj (r := r) e.left e.right := ⟨e,rfl,rfl⟩
  rw [jump,dif_pos h]
  apply congrArg z
  apply Subtype.ext
  rw [← h.choose.sides,h.choose_spec.1,h.choose_spec.2,e.sides]

theorem across (i j : Fin n) (ne : i ≠ j)
    (big : ¬ Collinear ℝ (cell r i ∩ cell r j)) :
    ∃ e : Panel r, e.val = cell r i ∩ cell r j ∧
      ((e.left = i ∧ e.right = j) ∨ (e.left = j ∧ e.right = i)) := by
  obtain ⟨a,b⟩ := r.common_internal ne big
  have a' := (r.common_internal ne.symm (by rw [inter_comm]; exact big)).1
  rw [inter_comm] at a'
  let e : Panel r := ⟨_,⟨i,a⟩,b⟩
  refine ⟨e,rfl,?_⟩
  rcases (e.owners i).mp a with hi|hi <;> rcases (e.owners j).mp a' with hj|hj
  · exact (ne (hi.trans hj.symm)).elim
  · exact Or.inl ⟨hi.symm,hj.symm⟩
  · exact Or.inr ⟨hj.symm,hi.symm⟩
  · exact (ne (hi.trans hj.symm)).elim

theorem exact_at (z : Panel r → F2) {x : X} (loc : LocalKernel K x)
    (exists_p : ∃ l : Fin n → F2, ∀ e : Panel r, x ∈ e.val → l e.right - l e.left = z e) :
    StarExact (cell r) (Adj (r := r)) (jump z) x := by
  constructor
  · obtain ⟨l,hl⟩ := exists_p
    refine ⟨l,?_⟩
    rintro _ _ ⟨e,rfl,rfl⟩ ha hb
    rw [jump_eq]
    exact hl e (e.sides ▸ (show x ∈ cell r e.left ∩ cell r e.right from ⟨ha,hb⟩))
  · intro f g hf hg i j hi hj
    have same (e : Panel r) (hx : x ∈ e.val) : f e.left - g e.left = f e.right - g e.right := by
      rw [← e.sides] at hx
      have a := hf _ _ ⟨e,rfl,rfl⟩ hx.1 hx.2
      have b := hg _ _ ⟨e,rfl,rfl⟩ hx.1 hx.2
      calc
        _ = f e.right - g e.right - (f e.right - f e.left) + (g e.right - g e.left) := by abel
        _ = _ := by rw [a,b,sub_add_cancel]
    let P k := f i - g i = f k - g k
    suffices h : P i ↔ P j from h.mp rfl
    refine incidentAgreement (asCover r) loc P ?_ i j hi hj
    intro a b xa xb ab big pa
    obtain ⟨e,eq,orient⟩ := across (r := r) a b ab big
    have m := same e (eq.symm ▸ (show x ∈ cell r a ∩ cell r b from ⟨xa,xb⟩))
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact pa.trans m
    · exact pa.trans m.symm

end Panel

#print axioms Panel.across
#print axioms Panel.exact_at
end
end PolyHex.Topp
