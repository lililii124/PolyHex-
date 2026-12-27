import MirrorBandFrustum

/-!
# Physical vertices and weights

The cut point in each column is disjoint from both caps. Weight one
is used at all cut points and on the first cap. The weight on the
second cap is the relative projective factor of its column.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
open Rational (Scalar Coords RationalMap)
open RealWeights (Positive lift)
open Projection (H PositiveOn F D)
open Reflection (flat solid)
noncomputable section

namespace Model
variable (P : Model)

theorem hi_mem (i) : P.hi i ∈ flat '' solid P.supports := by
  rw [P.solid_hull]
  exact x_mem_hull _ _ i

theorem lo_mem (i) : P.lo i ∈ flat '' solid P.supports := by
  rw [P.solid_hull]
  exact y_mem_hull _ _ i

theorem mid_mem (i) : mid i ∈ flat '' solid P.supports := by
  refine ⟨(base i,0),(P.mem_solid _).mpr ⟨base_mem i,?_⟩,rfl⟩
  exact (abs_zero (α := ℝ)).le.trans (P.height_pos (base_mem i)).le

theorem cap_mem (b) : P.endBody b ⊆ flat '' solid P.supports := by
  rw [endBody,P.solid_hull]
  apply convexHull_mono
  cases b
  · exact subset_union_left
  · exact subset_union_right

theorem cap_avoids_mid (b i) : mid i ∉ P.endBody b := by
  let L : X →ₗ[ℝ] ℝ := LinearMap.proj 2
  intro h
  cases b
  · have p : P.endBody false ⊆ {x | 0 < L x} := by
      apply convexHull_min _ (convex_halfSpace_gt L.isLinear 0)
      rintro _ ⟨j,rfl⟩
      exact P.height_pos (base_mem j)
    exact lt_irrefl (0:ℝ) (p h)
  · have p : P.endBody true ⊆ {x | L x < 0} := by
      apply convexHull_min _ (convex_halfSpace_lt L.isLinear 0)
      rintro _ ⟨j,rfl⟩
      exact neg_neg_of_pos (P.height_pos (base_mem j))
    exact lt_irrefl (0:ℝ) (p h)

#print axioms hi_mem
#print axioms lo_mem
#print axioms mid_mem
#print axioms cap_mem
#print axioms cap_avoids_mid
end Model

namespace Frustum
variable (B : Frustum)

theorem inj : InjOn (F B.e.toLinearMap) (flat '' solid B.model.supports) :=
  Projection.injOn_of_homogeneous B.e.injective B.epos

theorem x_inj : Function.Injective B.x := by
  intro i j e
  rw [← B.hi_chart.vertices i,← B.hi_chart.vertices j] at e
  have h : B.model.point (true,i) = B.model.point (true,j) :=
    B.inj (B.model.hi_mem i) (B.model.hi_mem j) e
  exact congrArg Prod.snd (B.model.point_inj h)

theorem y_inj : Function.Injective B.y := by
  intro i j e
  rw [← B.lo_chart.vertices i,← B.lo_chart.vertices j] at e
  have h := B.inj (B.model.lo_mem i) (B.model.lo_mem j) e
  rw [← B.model.flip_hi,← B.model.flip_hi] at h
  have t : B.model.point (true,i) = B.model.point (true,j) := Reflection.flatFlip.injective h
  exact congrArg Prod.snd (B.model.point_inj t)

theorem m_inj : Function.Injective B.m := by
  intro i j e
  rw [← B.map_mid i,← B.map_mid j] at e
  have h : B.model.point (false,i) = B.model.point (false,j) :=
    B.inj (B.model.mid_mem i) (B.model.mid_mem j) e
  exact congrArg Prod.snd (B.model.point_inj h)

theorem x_ne_y (i j) : B.x i ≠ B.y j := by
  intro e
  rw [← B.hi_chart.vertices,← B.lo_chart.vertices] at e
  have h := B.inj (B.model.hi_mem i) (B.model.lo_mem j) e
  have a : 0 < B.model.hi i 2 := B.model.height_pos (base_mem i)
  have c : B.model.lo j 2 < 0 := neg_neg_of_pos (B.model.height_pos (base_mem j))
  exact (lt_trans c a).ne (congrFun h.symm 2)

theorem m_mem (i) : B.m i ∈ hull B.x B.y := by
  rw [← B.onto,← B.map_mid]
  exact mem_image_of_mem _ (B.model.mid_mem i)

theorem m_off (b i) : B.m i ∉ B.cap b := by
  rw [← B.map_cap,← B.map_mid]
  rintro ⟨z,hz,h⟩
  have eq := B.inj (B.model.cap_mem b hz) (B.model.mid_mem i) h
  exact B.model.cap_avoids_mid b i (eq ▸ hz)

theorem m_off_x (i) : B.m i ∉ convexHull ℝ (range B.x) := B.m_off false i
theorem m_off_y (i) : B.m i ∉ convexHull ℝ (range B.y) := B.m_off true i

theorem m_ne_x (i j) : B.m i ≠ B.x j :=
  fun e => B.m_off_x i (e.symm ▸ subset_convexHull ℝ _ (mem_range_self j))

theorem m_ne_y (i j) : B.m i ≠ B.y j :=
  fun e => B.m_off_y i (e.symm ▸ subset_convexHull ℝ _ (mem_range_self j))

open scoped Classical

def alloc (z : X) : Positive :=
  if h : ∃ j, B.y j = z then ⟨B.μ h.choose,B.pos _⟩ else ⟨1,one_pos⟩

theorem alloc_x (i) : (B.alloc (B.x i)).val = 1 := by
  rw [alloc,dif_neg (show ¬∃ j, B.y j = B.x i from fun ⟨j,h⟩ => B.x_ne_y i j h.symm)]

theorem alloc_m (i) : (B.alloc (B.m i)).val = 1 := by
  rw [alloc,dif_neg (show ¬∃ j, B.y j = B.m i from fun ⟨j,h⟩ => B.m_ne_y i j h.symm)]

theorem alloc_y (i) : (B.alloc (B.y i)).val = B.μ i := by
  have h : ∃ j, B.y j = B.y i := ⟨i,rfl⟩
  rw [alloc,dif_pos h]
  exact congrArg B.μ (B.y_inj h.choose_spec)

theorem alloc_rat (r : B.Rational) (z) : Scalar (B.alloc z).val := by
  unfold alloc
  split
  · exact B.μ_rat r _
  · exact Scalar.one

#print axioms inj
#print axioms x_inj
#print axioms y_inj
#print axioms m_inj
#print axioms x_ne_y
#print axioms m_mem
#print axioms m_off
#print axioms m_off_x
#print axioms m_off_y
#print axioms m_ne_x
#print axioms m_ne_y
#print axioms alloc
#print axioms alloc_x
#print axioms alloc_m
#print axioms alloc_y
#print axioms alloc_rat
end Frustum
end
end PolyHex.MirrorBand
