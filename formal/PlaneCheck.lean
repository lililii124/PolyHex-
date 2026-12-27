import HexSupport
import TurnsReal
import Mathlib.Tactic.Ring

/-!
# Integer certificates for the six supporting planes

Every face uses three prescribed corners in inward order. Their cross
product gives its normal. The finite test also checks the fourth corner
and all four strict inequalities. Dividing all coordinates by a common
positive integer transports the result to real space.
-/
namespace PolyHex.HexSupport
open Cubical
open Turns (Point Quad sub)

namespace Integer

def cross (a b : Point) : Point :=
  ⟨a.y*b.z - a.z*b.y, a.z*b.x - a.x*b.z, a.x*b.y - a.y*b.x⟩

def dot (a b : Point) : ℤ := a.x*b.x + a.y*b.y + a.z*b.z

def normal (A B : Quad) : Fin 6 → Point :=
  ![cross (sub A.d A.a) (sub B.a A.a),
    cross (sub B.b A.b) (sub A.c A.b),
    cross (sub B.a A.a) (sub A.b A.a),
    cross (sub A.c A.d) (sub B.d A.d),
    cross (sub A.b A.a) (sub A.d A.a),
    cross (sub B.d B.a) (sub B.b B.a)]

def anchor (A B : Quad) : Fin 6 → Point := ![A.a,A.b,A.a,A.d,A.a,B.a]

def value (A B : Quad) (f : Fin 6) : ℤ :=
  dot (normal A B f) (anchor A B f)

def vertex (A B : Quad) (u : Corner) : Point :=
  (if u.2.2 then B else A).vertex (index u)

def Valid (A B : Quad) : Prop :=
  ∀ (f : Fin 6) (i j k : Bool),
    (On f (i,j,k) → dot (normal A B f) (vertex A B (i,j,k)) = value A B f) ∧
    (¬ On f (i,j,k) → value A B f < dot (normal A B f) (vertex A B (i,j,k)))

instance (A B : Quad) : Decidable (Valid A B) := by unfold Valid; infer_instance

noncomputable def cut (n : Point) : X →ₗ[ℝ] ℝ where
  toFun x := (n.x : ℝ) * x 0 + (n.y : ℝ) * x 1 + (n.z : ℝ) * x 2
  map_add' := by
    intro x y
    simp only [Pi.add_apply]
    ring
  map_smul' := by
    intro a x
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem cut_real (n x : Point) (d : ℤ) :
    cut n (x.real d) = (dot n x : ℝ) / d := by
  change (n.x : ℝ) * (x.x / (d : ℝ)) + (n.y : ℝ) * (x.y / (d : ℝ)) +
    (n.z : ℝ) * (x.z / (d : ℝ)) = _
  rw [dot]
  push_cast
  ring

theorem vertex_real (A B : Quad) (d : ℤ) (u : Corner) :
    stack (A.real d) (B.real d) u = (vertex A B u).real d := by
  rcases u with ⟨i,j,k⟩
  cases k <;> rfl

theorem planes {A B : Quad} {d : ℤ} (hd : 0 < d) (cert : Valid A B) :
    Nonempty (Planes (stack (A.real d) (B.real d))) := by
  refine ⟨⟨fun f => cut (normal A B f),fun f => (value A B f : ℝ) / d,?_,?_⟩⟩
  · rintro f ⟨i,j,k⟩ h
    rw [vertex_real,cut_real,(cert f i j k).1 h]
  · rintro f ⟨i,j,k⟩ h
    rw [vertex_real,cut_real]
    exact div_lt_div_of_pos_right (Int.cast_lt.mpr ((cert f i j k).2 h))
      (Int.cast_pos.mpr hd)

#print axioms normal
#print axioms Valid
#print axioms cut_real
#print axioms vertex_real
#print axioms planes

end Integer
end PolyHex.HexSupport
