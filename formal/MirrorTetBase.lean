import SideSolid
import TrianglePlanes
import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# A rational reflection tetrahedron

The mirror exchanges the last two vertices. The two vertical support
planes are fixed and the sloping plane produces the other two faces.
The positive center height is one quarter.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection
noncomputable section

def i : X := ![-1,-1,0]
def j : X := ![1,-1,0]
def u : X := ![0,1,1]
def v : X := ![0,1,-1]
def m : X := ![0,1,0]

def vertices : Fin 4 → X := ![i,j,u,v]
def halfVertices : Fin 4 → X := ![i,j,u,m]

def P : Supports (Fin 3) where
  η := 1/4
  n := ![-LinearMap.proj 1,
    (-2 : ℝ) • LinearMap.proj 0 + LinearMap.proj 1,
    (2 : ℝ) • LinearMap.proj 0 + LinearMap.proj 1]
  a := ![2,0,0]
  c := fun _ => 1
  pos := by norm_num
  up k := by fin_cases k <;> norm_num
  inside k := by fin_cases k <;> norm_num

theorem height_rational : Rational.Scalar P.η :=
  ⟨1/4,by change ((1/4 : ℚ) : ℝ) = 1/4; norm_num⟩

theorem rational (k : Fin 4) : RationalPoint (vertices k) := by
  intro a
  fin_cases k <;> fin_cases a <;> first
    | exact Rational.Scalar.zero
    | exact Rational.Scalar.one
    | exact ⟨-1,by norm_num [vertices,i,j,u,v]⟩

theorem m_rational : RationalPoint m := by
  intro a
  fin_cases a <;> first | exact Rational.Scalar.zero | exact Rational.Scalar.one

theorem m_midpoint : midpoint ℝ u v = m := by
  rw [midpoint_eq_smul_add,invOf_eq_inv]
  funext a
  fin_cases a <;> norm_num [u,v,m]

theorem m_mean : (1/2 : ℝ) • u + (1/2 : ℝ) • v = m := by
  funext a
  fin_cases a <;> norm_num [u,v,m]

theorem flip_i : flatFlip i = i := by
  change flat (mirror (flat.symm i)) = i
  rw [flat_symm,mirror,flat_apply]
  simp [i]

theorem flip_j : flatFlip j = j := by
  change flat (mirror (flat.symm j)) = j
  rw [flat_symm,mirror,flat_apply]
  simp [j]

theorem flip_u : flatFlip u = v := rfl

theorem flip_v : flatFlip v = u := by
  change flat (mirror (flat.symm v)) = u
  rw [flat_symm,mirror,flat_apply]
  simp [u,v]

theorem flip_m : flatFlip m = m := by
  change flat (mirror (flat.symm m)) = m
  rw [flat_symm,mirror,flat_apply]
  simp [m]

theorem flip_vertex (k : Fin 4) :
    flatFlip (vertices k) = vertices (Equiv.swap 2 3 k) := by
  fin_cases k
  · exact flip_i
  · exact flip_j
  · exact flip_u
  · exact flip_v

def support (z : Point) : Fin 3 → ℝ :=
  ![-z.1 1 + 2 * z.2,-2 * z.1 0 + z.1 1,2 * z.1 0 + z.1 1]

theorem support_eq (z : Point) (k : Fin 3) :
    P.n k z.1 + P.a k * z.2 = support z k := by
  fin_cases k <;> simp [P,support]

theorem mem_upper (z : Point) :
    z ∈ upper P ↔ 0 ≤ z.2 ∧ -z.1 1 + 2 * z.2 ≤ 1 ∧
      -2 * z.1 0 + z.1 1 ≤ 1 ∧ 2 * z.1 0 + z.1 1 ≤ 1 := by
  change (0 ≤ z.2 ∧ ∀ k, P.n k z.1 + P.a k * z.2 ≤ 1) ↔ _
  simp only [support_eq]
  refine and_congr_right (fun _ => ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩)
  rintro ⟨h₀,h₁,h₂⟩ k
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂

theorem mem_solid (z : Point) :
    z ∈ solid P ↔ -z.1 1 + 2 * |z.2| ≤ 1 ∧
      -2 * z.1 0 + z.1 1 ≤ 1 ∧ 2 * z.1 0 + z.1 1 ≤ 1 := by
  have eq : z ∈ solid P ↔ (z.1,|z.2|) ∈ upper P :=
    ⟨fun h => ⟨abs_nonneg _,h⟩,fun h => h.2⟩
  rw [eq,mem_upper,and_iff_right (abs_nonneg z.2)]

theorem height : HeightBound P := by
  refine ⟨1,one_pos,?_⟩
  intro z hz
  obtain ⟨_,h₀,h₁,h₂⟩ := (mem_upper z).mp hz
  linarith only [h₀,h₁,h₂]

private theorem frame_independent (t : ℝ) (ht : t ≠ 1) :
    AffineIndependent ℝ ![i,j,u,(![0,1,t] : X)] := by
  apply (affineIndependent_iff_of_fintype ℝ _).mpr
  intro w mass eq
  rw [Finset.weightedVSub_eq_linear_combination _ mass,Fin.sum_univ_four] at eq
  rw [Fin.sum_univ_four] at mass
  have x : w 0 * -1 + w 1 * 1 + w 2 * 0 + w 3 * 0 = 0 := congrFun eq 0
  have y : w 0 * -1 + w 1 * -1 + w 2 * 1 + w 3 * 1 = 0 := congrFun eq 1
  have z : w 0 * 0 + w 1 * 0 + w 2 * 1 + w 3 * t = 0 := congrFun eq 2
  have last : w 3 = 0 := (mul_eq_zero.mp
    (show w 3 * (t - 1) = 0 by linarith only [mass,y,z])).resolve_right (sub_ne_zero.mpr ht)
  intro k
  fin_cases k
  · change w 0 = 0
    linarith only [x,y,mass,last]
  · change w 1 = 0
    linarith only [x,y,mass,last]
  · change w 2 = 0
    linarith only [y,mass,last]
  · exact last

theorem indep : AffineIndependent ℝ vertices := frame_independent (-1) (by norm_num)

theorem half_indep : AffineIndependent ℝ halfVertices := frame_independent 0 zero_ne_one

#print axioms P
#print axioms height_rational
#print axioms rational
#print axioms m_rational
#print axioms m_midpoint
#print axioms m_mean
#print axioms flip_i
#print axioms flip_j
#print axioms flip_u
#print axioms flip_v
#print axioms flip_m
#print axioms flip_vertex
#print axioms support
#print axioms support_eq
#print axioms mem_upper
#print axioms mem_solid
#print axioms height
#print axioms indep
#print axioms half_indep

end
end PolyHex.MirrorTet
