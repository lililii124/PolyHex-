import BitExtension
import Prescribed

/-!
# A singular cocycle extending the boundary prescription

The extension works for the whole space at once. A formal sum of singular
rims and prescribed segments defines a vector by evaluation on all unsigned
path tests. If that vector is zero, the prescribed part bounds. This is
exactly the obstruction to assigning one to every prescribed edge and zero
to every singular rim. We use a maximal extension on the test-vector space.
-/
namespace PolyHex.Singular
open Parity BitExtension TriangleSystem Necessity
local infixl:65 " ⊕₂ " => addBit

abbrev Probe := {w : Path → Bool // Test w}
def encode (p : Path) : Vec Probe := fun w => w.val p
def prescribed {q : ℕ} (e : Fin q → X × X) (w : Probe) (i : Fin q) :=
  w.val (line (e i).1 (e i).2)

variable {K : Set X} {q : ℕ}
def relations (K : Set X) (e : Fin q → X × X) : Set (Vec Probe × Bool) :=
  {p | ∃ (c : List (Simplex K)) (v : Fin q → Bool),
    p.2 = Boundary.parity v ∧ ∀ w : Probe,
      p.1 w = total c (rim w.val) ⊕₂ dot v (prescribed e w)}

private theorem appended {α : Type} (a b : List α) (f : α → Bool) :
    total (a ++ b) f = total a f ⊕₂ total b f := by
  induction a with
  | nil => rfl
  | cons i a ih =>
    rw [List.cons_append,total,ih,total,bit_assoc]

theorem consistent {e : Fin q → X × X} (h : EvenBoundaries K e) :
    Good (relations K e) := by
  constructor
  · refine ⟨[],fun _ => false,(parity_of_zero _ (fun _ => rfl)).symm,?_⟩
    intro w
    rw [dot_zero]
    rfl
  · rintro x y b c ⟨s,u,hu,hs⟩ ⟨t,v,hv,ht⟩
    refine ⟨s ++ t,fun j => u j ⊕₂ v j,?_,?_⟩
    · change b = Boundary.parity u at hu
      change c = Boundary.parity v at hv
      rw [← dot_ones,dot_add,dot_ones,dot_ones,← hu,← hv]
    · intro w
      change (x w ⊕₂ y w) = _
      change ∀ w : Probe, x w = _ at hs
      change ∀ w : Probe, y w = _ at ht
      rw [hs,ht,dot_add,appended,bit_interchange]
  · rintro b ⟨c,v,hb,hc⟩
    refine hb.trans (h v ⟨c,?_⟩)
    intro w hw
    exact (by decide : ∀ a b : Bool, false = a ⊕₂ b → a = b) _ _ (hc ⟨w,hw⟩)

structure Extension (K : Set X) (e : Fin q → X × X) where
  val : Path → Bool
  test : Test val
  vanishes : ∀ s : Simplex K, rim val s = false
  one : ∀ i, val (line (e i).1 (e i).2) = true

theorem extend_singular {e : Fin q → X × X} (h : EvenBoundaries K e) :
    Nonempty (Extension K e) := by
  obtain ⟨f,agree,_,add⟩ := BitExtension.extend _ (consistent h)
  refine ⟨⟨fun a => f (encode a),⟨?_,?_⟩,?_,?_⟩⟩
  · intro a b hab
    exact congrArg f (funext fun w => w.property.congr hab)
  · intro a
    exact congrArg f (funext fun w => w.property.reverse a)
  · intro s
    unfold rim
    rw [← add,← add]
    apply agree
    refine ⟨[s],fun _ => false,(parity_of_zero _ (fun _ => rfl)).symm,?_⟩
    intro w
    rw [dot_zero,total,total]
    change rim w.val s = (rim w.val s ⊕₂ false) ⊕₂ false
    cases rim w.val s <;> rfl
  · intro i
    apply agree
    refine ⟨[],Boundary.point i,(Boundary.parity_point i).symm,?_⟩
    intro w
    rw [dot_point]
    rfl

theorem Extension.even {e : Fin q → X × X} (E : Extension K e) : EvenBoundaries K e := by
  rintro v ⟨c,hc⟩
  have eq := hc E.val E.test
  have hv : total c (rim E.val) = false := by
    clear hc eq
    induction c with
    | nil => rfl
    | cons s c ih =>
      rw [total,E.vanishes,ih]
      rfl
  rw [hv,funext E.one,dot_ones] at eq
  exact eq.symm

theorem extension_iff (K : Set X) (e : Fin q → X × X) :
    EvenBoundaries K e ↔ Nonempty (Extension K e) :=
  ⟨extend_singular,fun ⟨E⟩ => E.even⟩

#print axioms consistent
#print axioms extend_singular
#print axioms Extension.even
#print axioms extension_iff

end PolyHex.Singular
