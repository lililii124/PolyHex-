import TurnBands
import FacetGeometry
import Mathlib.Tactic.FieldSimp

/-!
# Interior and supporting faces of the reference pyramid

A strict point projects radially from the apex into the base square.
The bottom square and the exit triangle are contained in the frontier
by the inequalities at the five vertices.
-/
namespace PolyHex.Turns
open Set
open Frame (referencePyramid)

private theorem square_point {x y : ℝ} (xl : -72 ≤ x) (xh : x ≤ 72)
    (yl : -72 ≤ y) (yh : y ≤ 72) : ![x,y,0] ∈ roof := by
  have corner (j) : referencePyramid j ∈ roof :=
    subset_convexHull ℝ _ (mem_range_self _)
  have across (t : ℝ) (a : ![-72,t,0] ∈ roof) (b : ![72,t,0] ∈ roof) :
      ![x,t,0] ∈ roof := by
    apply roof_convex.segment_subset a b
    refine ⟨(72-x)/144,(72+x)/144,by linarith,by linarith,by ring,?_⟩
    funext i
    fin_cases i <;> simp <;> ring
  apply roof_convex.segment_subset (across (-72) (corner 0) (corner 1))
    (across 72 (corner 3) (corner 2))
  refine ⟨(72-y)/144,(72+y)/144,by linarith,by linarith,by ring,?_⟩
  funext i
  fin_cases i <;> simp <;> ring

private theorem strict_point {p : Cubical.X}
    (hz : 0 < p 2) (hx : p 2 + p 0 < 72) (hx' : p 2 - p 0 < 72)
    (hy : p 2 + p 1 < 72) (hy' : p 2 - p 1 < 72) : p ∈ roof := by
  have r : 0 < 72 - p 2 := by linarith
  have a : ![72 * p 0 / (72-p 2),72 * p 1 / (72-p 2),0] ∈ roof :=
    square_point ((le_div_iff₀ r).mpr (by linarith)) ((div_le_iff₀ r).mpr (by linarith))
      ((le_div_iff₀ r).mpr (by linarith)) ((div_le_iff₀ r).mpr (by linarith))
  have apex : referencePyramid 4 ∈ roof := subset_convexHull ℝ _ (mem_range_self _)
  apply roof_convex.segment_subset a apex
  refine ⟨(72-p 2)/72,p 2/72,by linarith,by linarith,by ring,?_⟩
  funext i
  fin_cases i <;> simp [referencePyramid] <;> field_simp [r.ne'] <;> ring

theorem strict_interior {p : Cubical.X}
    (hz : 0 < p 2) (hx : p 2 + p 0 < 72) (hx' : p 2 - p 0 < 72)
    (hy : p 2 + p 1 < 72) (hy' : p 2 - p 1 < 72) : p ∈ interior roof := by
  let A := {q : Cubical.X | 0 < q 2} ∩ {q | q 2 + q 0 < 72} ∩ {q | q 2 - q 0 < 72} ∩
    {q | q 2 + q 1 < 72} ∩ {q | q 2 - q 1 < 72}
  have c (j : Fin 3) : Continuous (fun q : Cubical.X => q j) := continuous_apply j
  have o : IsOpen A :=
    ((((isOpen_lt continuous_const (c 2)).inter
      (isOpen_lt ((c 2).add (c 0)) continuous_const)).inter
      (isOpen_lt ((c 2).sub (c 0)) continuous_const)).inter
      (isOpen_lt ((c 2).add (c 1)) continuous_const)).inter
      (isOpen_lt ((c 2).sub (c 1)) continuous_const)
  have sub : A ⊆ roof := by
    rintro q ⟨⟨⟨⟨z,x⟩,x'⟩,y⟩,y'⟩
    exact strict_point z x x' y y'
  exact interior_maximal sub o ⟨⟨⟨⟨hz,hx⟩,hx'⟩,hy⟩,hy'⟩

private theorem supported {V : Set Cubical.X} (sub : V ⊆ range referencePyramid)
    (L : Cubical.X →ₗ[ℝ] ℝ) (d : ℝ) (weak : ∀ j, L (referencePyramid j) ≤ d)
    (eq : ∀ x ∈ V, L x = d) (w : Cubical.X) (hw : d < L w) :
    convexHull ℝ V ⊆ frontier roof := by
  have closed : roof ⊆ {x | L x ≤ d} := by
    apply convexHull_min _ (convex_halfSpace_le L.isLinear d)
    rintro _ ⟨i,rfl⟩
    exact weak i
  have plane : convexHull ℝ V ⊆ {x | L x = d} :=
    convexHull_min (fun x hx => eq x hx) (convex_hyperplane L.isLinear d)
  rw [roof_compact.isClosed.frontier_eq]
  intro x hx
  refine ⟨convexHull_mono sub hx,?_⟩
  intro hit
  obtain ⟨_,hi,a,b,_,hb,sum,rfl⟩ := FacetGeometry.near_point isOpen_interior hit w
  have bound : L (a • x + b • w) ≤ d := closed (interior_subset hi)
  have onPlane : L x = d := plane hx
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,onPlane] at bound
  exact (not_lt_of_ge bound) (calc
    d = a*d + b*d := by rw [← add_mul,sum,one_mul]
    _ < a*d + b*L w := add_lt_add_left (mul_lt_mul_of_pos_left hw hb) _)

theorem base_frontier : base ⊆ frontier roof := by
  let L : Cubical.X →ₗ[ℝ] ℝ := -LinearMap.proj 2
  refine supported (V := range (fun j : Fin 4 => referencePyramid j.castSucc))
    ?_ L 0 ?_ ?_ ![0,0,-1] ?_
  · rintro _ ⟨j,rfl⟩
    exact mem_range_self _
  · intro j
    fin_cases j <;> norm_num [L,referencePyramid]
  · rintro _ ⟨j,rfl⟩
    fin_cases j <;> norm_num [L,referencePyramid]
  · norm_num [L]

theorem exit_frontier : convexHull ℝ (range exitTri) ⊆ frontier roof := by
  let L := (LinearMap.proj 2 : Cubical.X →ₗ[ℝ] ℝ) - (LinearMap.proj 1 : Cubical.X →ₗ[ℝ] ℝ)
  refine supported ?_ L 72 ?_ ?_ ![0,0,73] ?_
  · rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
  · intro j
    fin_cases j <;> norm_num [L,referencePyramid]
  · rintro _ ⟨j,rfl⟩
    fin_cases j <;> norm_num [L,exitTri,referencePyramid]
  · norm_num [L]

theorem aperture_frontier : Aperture.cap exitTri ⊆ frontier roof := by
  refine Subset.trans (convexHull_min ?_ (convex_convexHull _ _)) exit_frontier
  rintro _ ⟨j,rfl⟩
  exact Aperture.corner_mem _ _

#print axioms strict_interior
#print axioms base_frontier
#print axioms exit_frontier
#print axioms aperture_frontier

end PolyHex.Turns
