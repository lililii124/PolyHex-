import Reflection
import Rational

/-!
# A rational choice of the reflection height

Shrinking the height preserves all strict support inequalities at the
two centers. The polytope, the prescribed surfaces and the mirror
section depend only on the unchanged support data.
-/
namespace PolyHex.Reflection.Supports
open Rational
noncomputable section

variable {ι : Type*} (P : Supports ι)

theorem height_exists : ∃ t : ℝ, 0 < t ∧ t < P.η ∧ Scalar t := by
  obtain ⟨q,hq,lt⟩ := exists_rat_btwn P.pos
  exact ⟨q,hq,lt,q,rfl⟩

def rationalize : Supports ι where
  η := Classical.choose P.height_exists
  n := P.n
  a := P.a
  c := P.c
  pos := (Classical.choose_spec P.height_exists).1
  up := P.up
  inside i := (mul_le_mul_of_nonneg_right
    (Classical.choose_spec P.height_exists).2.1.le (P.up i)).trans_lt (P.inside i)

theorem rationalize_eta : Scalar P.rationalize.η :=
  (Classical.choose_spec P.height_exists).2.2

theorem rationalize_lt : P.rationalize.η < P.η :=
  (Classical.choose_spec P.height_exists).2.1

theorem rationalize_upper : upper P.rationalize = upper P := rfl

theorem rationalize_surface : surface P.rationalize = surface P := rfl

theorem rationalize_solid : solid P.rationalize = solid P := rfl

theorem rationalize_section : section0 P.rationalize = section0 P := rfl

theorem rationalize_rim : rim P.rationalize = rim P := rfl

theorem rationalize_bound : HeightBound P.rationalize ↔ HeightBound P := Iff.rfl

theorem rational_height :
    ∃ Q : Supports ι, Scalar Q.η ∧ Q.η < P.η ∧ Q.n = P.n ∧ Q.a = P.a ∧ Q.c = P.c ∧
      upper Q = upper P ∧ surface Q = surface P ∧ solid Q = solid P ∧
      section0 Q = section0 P ∧ rim Q = rim P ∧ (HeightBound Q ↔ HeightBound P) :=
  ⟨P.rationalize,P.rationalize_eta,P.rationalize_lt,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Iff.rfl⟩

#print axioms height_exists
#print axioms rationalize
#print axioms rationalize_eta
#print axioms rationalize_lt
#print axioms rationalize_upper
#print axioms rationalize_surface
#print axioms rationalize_solid
#print axioms rationalize_section
#print axioms rationalize_rim
#print axioms rationalize_bound
#print axioms rational_height

end
end PolyHex.Reflection.Supports
