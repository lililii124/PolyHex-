import MirrorBandModel
import SolidFrontier

/-!
# Convex hulls of the symmetric band and its upper half

Interpolate in each horizontal coordinate on the two affine graphs.
The vertical segment joining these graphs then fills the entire band.
-/
namespace PolyHex.MirrorBand
open Reflection Set Cubical
noncomputable section

private theorem horizontal {S : Set Plane} (cv : Convex ℝ S) (corner : ∀ i j, xy i j ∈ S)
    {x : Plane} (hx : x ∈ square) : x ∈ S := by
  have h := abs_le.mp hx.1
  have k := abs_le.mp hx.2
  have step (j : Bool) : ![x 0,sign j] ∈ S := by
    apply cv.segment_subset (corner false j) (corner true j)
    refine ⟨(1-x 0)/2,(1+x 0)/2,by linarith,by linarith,by ring,?_⟩
    funext i
    cases j <;> fin_cases i <;> simp [xy,sign] <;> ring
  apply cv.segment_subset (step false) (step true)
  refine ⟨(1-x 1)/2,(1+x 1)/2,by linarith,by linarith,by ring,?_⟩
  funext i
  fin_cases i <;> simp [sign] <;> ring

private theorem vertical (x : Plane) {l z h : ℝ} (lh : l < h) (lz : l ≤ z) (zh : z ≤ h) :
    flat (x,z) ∈ segment ℝ (flat (x,l)) (flat (x,h)) := by
  have pos := sub_pos.mpr lh
  let a := (h-z)/(h-l)
  let b := (z-l)/(h-l)
  have one : a+b = 1 := by
    unfold a b
    rw [← add_div,sub_add_sub_cancel,div_self pos.ne']
  refine ⟨a,b,div_nonneg (sub_nonneg.mpr zh) pos.le,
    div_nonneg (sub_nonneg.mpr lz) pos.le,one,?_⟩
  rw [← map_smul,← map_smul,← map_add]
  apply congrArg flat
  apply Prod.ext
  · change a • x + b • x = x
    rw [← add_smul,one,one_smul]
  · change a*l + b*h = z
    unfold a b
    field_simp [pos.ne']
    ring

namespace Model
variable (D : Model)

/-- The false case has the mirror as its lower cap. -/
def bottom (full : Bool) (x : Plane) : ℝ := if full then -D.height x else 0
def region (full : Bool) : Set Point := if full then solid D.supports else upper D.supports
def vertex (full : Bool) (u : Corner) : X :=
  let x := xy u.1 u.2.1
  flat (x,if u.2.2 then D.height x else D.bottom full x)

theorem mem_region (full : Bool) (v : Point) :
    v ∈ D.region full ↔ v.1 ∈ square ∧ D.bottom full v.1 ≤ v.2 ∧ v.2 ≤ D.height v.1 := by
  cases full
  · rw [region,if_neg (by decide),D.mem_upper]
    exact and_left_comm
  · rw [region,if_pos rfl,D.mem_solid,abs_le]
    rfl

theorem strict (full : Bool) {x : Plane} (h : x ∈ square) :
    D.bottom full x < D.height x := by
  have pos := D.height_pos h
  cases full
  · exact pos
  · exact neg_lt_self pos

theorem region_convex (full : Bool) : Convex ℝ (D.region full) := by
  cases full
  · have eq : D.region false = solid D.supports ∩ {z | 0 ≤ z.2} := by
      ext v
      rw [mem_region,mem_inter_iff,mem_solid,abs_le]
      change (_ ∧ 0 ≤ v.2 ∧ _) ↔ (_ ∧ _ ∧ _) ∧ 0 ≤ v.2
      refine ⟨fun h => ⟨⟨h.1,?_,h.2.2⟩,h.2.1⟩,fun h => ⟨h.1.1,h.2,h.1.2.2⟩⟩
      exact (neg_nonpos.mpr (D.height_pos h.1).le).trans h.2.1
    rw [eq]
    exact (solid_convex _).inter (convex_halfSpace_ge (LinearMap.snd ℝ Plane ℝ).isLinear 0)
  · exact solid_convex _

private def graph (t : ℝ) (x : Plane) : X := flat (x,t * D.height x)

private theorem graph_mem {S : Set X} (cv : Convex ℝ S) (t : ℝ)
    (mem : ∀ i j, D.graph t (xy i j) ∈ S) {x : Plane} (hx : x ∈ square) :
    D.graph t x ∈ S := by
  refine horizontal (S := D.graph t ⁻¹' S) ?_ mem hx
  intro p hp q hq a b ha hb tot
  have eq : D.graph t (a • p + b • q) = a • D.graph t p + b • D.graph t q := by
    unfold graph
    rw [← map_smul,← map_smul,← map_add]
    apply congrArg flat
    apply Prod.ext
    · rfl
    · change t * D.height (a • p + b • q) = a * (t * D.height p) + b * (t * D.height q)
      simp only [height,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination -t * D.c * tot
  rw [mem_preimage,eq]
  exact cv hp hq ha hb tot

theorem region_hull (full : Bool) :
    flat '' D.region full = HexSupport.body (D.vertex full) := by
  have cv := convex_convexHull ℝ (range (D.vertex full))
  apply Subset.antisymm
  · rintro _ ⟨⟨x,z⟩,mem,rfl⟩
    obtain ⟨hx,lz,zh⟩ := (D.mem_region full _).mp mem
    change x ∈ square at hx
    have top : flat (x,D.height x) ∈ HexSupport.body (D.vertex full) := by
      rw [← one_mul (D.height x)]
      exact D.graph_mem cv 1 (fun i j => by
        rw [graph,one_mul]
        exact HexSupport.mem_body _ (i,j,true)) hx
    have bot : flat (x,D.bottom full x) ∈ HexSupport.body (D.vertex full) := by
      let t : ℝ := if full then -1 else 0
      have eq (y : Plane) : D.bottom full y = t * D.height y := by
        cases full <;> simp [t,bottom]
      rw [eq]
      exact D.graph_mem cv t (fun i j => by
        rw [graph,← eq]
        exact HexSupport.mem_body _ (i,j,false)) hx
    exact cv.segment_subset bot top (vertical x (D.strict full hx) lz zh)
  · apply convexHull_min _ ((D.region_convex full).linear_image flat.toLinearMap)
    rintro _ ⟨⟨i,j,k⟩,rfl⟩
    apply mem_image_of_mem flat
    rw [D.mem_region]
    have le := (D.strict full (xy_mem i j)).le
    cases k
    · exact ⟨xy_mem i j,le_rfl,le⟩
    · exact ⟨xy_mem i j,le,le_rfl⟩

theorem vertex_eq (full : Bool) (u : Corner) :
    D.vertex full u = HexSupport.stack (if full then D.lo else mid) D.hi u := by
  rcases u with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> cases full <;> rfl

theorem solid_hull : flat '' solid D.supports = convexHull ℝ (range D.hi ∪ range D.lo) := by
  have h := D.region_hull true
  rw [funext (D.vertex_eq true),if_pos rfl,HexSupport.stack_body] at h
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,union_comm] at h
  exact h

theorem upper_hull : flat '' upper D.supports = convexHull ℝ (range D.hi ∪ range mid) := by
  have h := D.region_hull false
  rw [funext (D.vertex_eq false),if_neg (by decide),HexSupport.stack_body] at h
  rw [convexHull_convexHull_union_left,convexHull_convexHull_union_right,union_comm] at h
  exact h

#print axioms bottom
#print axioms region
#print axioms vertex
#print axioms mem_region
#print axioms strict
#print axioms region_convex
#print axioms region_hull
#print axioms vertex_eq
#print axioms solid_hull
#print axioms upper_hull
end Model
end
end PolyHex.MirrorBand
