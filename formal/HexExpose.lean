import HexBasis

/-!
# Exposed quadrangles in the eight-point hull

Strictness off each coordinate face identifies all its generators.
At a corner the three tight equations determine both endpoints of
any open segment through the corner.
-/
namespace PolyHex.HexSupport
open Cubical Set Prescribed CubeExample

theorem mem_body (p : Corner → X) (u : Corner) : p u ∈ body p :=
  subset_convexHull ℝ _ (mem_range_self _)

theorem side_mem (p : Corner → X) (f : Fin 6) (j : Fin 4) : p (cycle f j) ∈ sideBody p f :=
  subset_convexHull ℝ _ ⟨j,rfl⟩

theorem side_convex (p : Corner → X) (f : Fin 6) : Convex ℝ (sideBody p f) :=
  convex_convexHull ℝ _

theorem on_cycle : ∀ f u, On f u ↔ ∃ i, cycle f i = u := by decide

namespace Planes
variable {p : Corner → X} (P : Planes p)

theorem minimal (f : Fin 6) {x : X} (hx : x ∈ body p) : P.rhs f ≤ P.cut f x := by
  have h : range p ⊆ {z | P.rhs f ≤ P.cut f z} := by
    rintro _ ⟨u,rfl⟩
    exact P.lower f u
  exact convexHull_min h (convex_halfSpace_ge (P.cut f).isLinear (P.rhs f)) hx

theorem lock (f : Fin 6) {x y z : X} (hx : x ∈ body p) (hy : y ∈ body p)
    (hz : P.cut f z = P.rhs f) (line : z ∈ openSegment ℝ x y) :
    P.cut f x = P.rhs f ∧ P.cut f y = P.rhs f := by
  obtain ⟨a,b,ha,hb,sum,rfl⟩ := line
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  have one : a * P.rhs f + b * P.rhs f = P.rhs f := by rw [← add_mul,sum,one_mul]
  have ax := mul_le_mul_of_nonneg_left (P.minimal f hx) ha.le
  have by' := mul_le_mul_of_nonneg_left (P.minimal f hy) hb.le
  exact ⟨mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [hz,one,by']) ax),
    mul_left_cancel₀ hb.ne' (le_antisymm (by linarith only [hz,one,ax]) by')⟩

include P in
theorem extreme_vertex (u : Corner) : p u ∈ (body p).extremePoints ℝ := by
  refine ⟨mem_body p u,?_⟩
  intro x hx y hy line
  have h (i : Fin 3) := P.lock _ hx hy (P.eq _ _ (wall_on u i)) line
  exact ⟨P.local_injective u (funext (fun i => (h i).1.trans (P.at_self u i).symm)),
    P.local_injective u (funext (fun i => (h i).2.trans (P.at_self u i).symm))⟩

theorem exposed (f : Fin 6) :
    IsExtreme ℝ (body p) (body p ∩ {x | P.cut f x = P.rhs f}) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz h
  have e := P.lock f hx hy hz.2 h
  exact ⟨⟨hx,e.1⟩,⟨hy,e.2⟩⟩

theorem side_eq (f : Fin 6) :
    sideBody p f = body p ∩ {x | P.cut f x = P.rhs f} := by
  have cv := (convex_convexHull ℝ (range p)).inter (convex_hyperplane (P.cut f).isLinear (P.rhs f))
  refine Eq.trans ?_ (PyramidFaces.generated_by_vertices cv (P.exposed f)).symm
  unfold sideBody
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨⟨cycle f j,rfl⟩,mem_body p _,P.eq _ _ (cycle_side f j)⟩
  · rintro ⟨⟨u,rfl⟩,_,e⟩
    obtain ⟨i,rfl⟩ := (on_cycle f u).mp ((P.on_iff f u).mp e)
    exact ⟨i,rfl⟩

include P in
theorem side_extreme (f : Fin 6) : IsExtreme ℝ (body p) (sideBody p f) :=
  (P.side_eq f).symm ▸ P.exposed f

include P in
theorem side_iff (f : Fin 6) (u : Corner) : p u ∈ sideBody p f ↔ On f u := by
  rw [P.side_eq,mem_inter_iff,mem_setOf_eq,P.on_iff,and_iff_right (mem_body p u)]

include P in
theorem side_order {f g : Fin 6} (sub : sideBody p f ⊆ sideBody p g) : f = g := by
  have comp : ∀ a b, (∀ u, On a u → On b u) → a = b := by decide
  exact comp f g fun u hu => (P.side_iff g u).mp (sub ((P.side_iff f u).mpr hu))

#print axioms minimal
#print axioms lock
#print axioms extreme_vertex
#print axioms exposed
#print axioms side_eq
#print axioms side_extreme
#print axioms side_iff
#print axioms side_order
end Planes

#print axioms mem_body
#print axioms side_mem
#print axioms side_convex
#print axioms on_cycle
end PolyHex.HexSupport
