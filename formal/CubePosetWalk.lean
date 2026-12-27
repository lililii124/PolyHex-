import HexBasis
import ConeSimplex
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Coordinate products and descent along cube edges

The corner set of any geometric face is a product of three subsets
of the two-element coordinate set. Conversely, a linear functional
nondecreasing along the three edges out of a corner attains its minimum
there. For the latter statement we expose a face by a minimum slope
and use the prescribed walk in that face to find a descending neighbor.
-/
namespace PolyHex.Cubical
open Set
open CubeExample (coords)
open HexSupport (flip)

/-- Includes the empty face and the full cube. -/
def Subcube (U : Set Corner) : Prop :=
  ∃ D : Fin 3 → Set Bool, ∀ u, u ∈ U ↔ ∀ i, coords u i ∈ D i

theorem subcube_iff_walk {U : Set Corner} :
    Subcube U ↔ ∀ u v, u ∈ U → v ∈ U → first u v ∈ U ∧ second u v ∈ U := by
  constructor
  · rintro ⟨D,h⟩ u v hu hv
    have a := (h u).mp hu
    have b := (h v).mp hv
    refine ⟨(h _).mpr ?_,(h _).mpr ?_⟩
    · intro i
      fin_cases i
      · exact b 0
      · exact a 1
      · exact a 2
    · intro i
      fin_cases i
      · exact b 0
      · exact b 1
      · exact a 2
  · intro walk
    refine ⟨fun i => (fun u => coords u i) '' U,fun u => ⟨fun hu i => ⟨u,hu,rfl⟩,?_⟩⟩
    intro h
    obtain ⟨x,hx,ex⟩ := h 0
    obtain ⟨y,hy,ey⟩ := h 1
    obtain ⟨z,hz,ez⟩ := h 2
    have eq : second z (first y x) = u := Prod.ext ex (Prod.ext ey ez)
    exact eq ▸ (walk _ _ hz (walk _ _ hy hx).1).2

namespace HexCell
variable (c : HexCell)

def cornerHull (U : Set Corner) := convexHull ℝ (c.corner '' U)

theorem cornerHull_preimage (U : Set Corner) : c.corner ⁻¹' c.cornerHull U = U := by
  have sub : c.cornerHull U ⊆ c.body := by
    rw [c.hull]
    exact convexHull_mono (image_subset_range _ _)
  ext u
  constructor
  · intro hu
    have vertex : c.corner u ∈ (c.cornerHull U).extremePoints ℝ :=
      inter_extremePoints_subset_extremePoints_of_subset sub ⟨hu,c.extreme u⟩
    obtain ⟨w,hw,eq⟩ := extremePoints_convexHull_subset vertex
    exact c.injective eq ▸ hw
  · exact fun h => subset_convexHull ℝ _ ⟨u,h,rfl⟩

theorem face_generated {S : Set X} (cv : Convex ℝ S) (ex : IsExtreme ℝ c.body S) :
    c.cornerHull (c.corner ⁻¹' S) = S := by
  rw [c.hull] at ex
  rw [cornerHull,image_preimage_eq_inter_range,inter_comm]
  exact (PyramidFaces.generated_by_vertices cv ex).symm

theorem face_subcube {S : Set X} (cv : Convex ℝ S) (ex : IsExtreme ℝ c.body S) :
    Subcube (c.corner ⁻¹' S) :=
  subcube_iff_walk.mpr (c.face_walk S cv ex)

/-- A finite hull separates a face's affine span from the convex hull of
all remaining vertices. The functional is constant on the affine span. -/
theorem expose_at {S : Set X} (cv : Convex ℝ S) (ex : IsExtreme ℝ c.body S)
    {u : Corner} (hu : c.corner u ∈ S) :
    ∃ L : X →ₗ[ℝ] ℝ, (∀ v, c.corner v ∈ S → L (c.corner v - c.corner u) = 0) ∧
      ∀ v, c.corner v ∉ S → 0 < L (c.corner v - c.corner u) := by
  let A := affineSpan ℝ S
  let V := range c.corner \ S
  have off : convexHull ℝ V ⊆ c.body \ S := by
    apply convexHull_min _ (ex.convex_diff c.convex)
    rintro _ ⟨⟨v,rfl⟩,h⟩
    exact ⟨c.inside v,h⟩
  have dis : Disjoint (↑A : Set X) (convexHull ℝ V) := by
    apply disjoint_left.mpr
    intro x hx hv
    have span : x ∈ affineSpan ℝ (range (Subtype.val : S → X)) := by
      rw [Subtype.range_coe]
      exact hx
    obtain ⟨y,hy,r,hr,hit⟩ := ConeSimplex.span_witness span
    rw [Subtype.range_coe,cv.convexHull_eq] at hy hit
    exact (off hv).2 ((ex.2 (off hv).1 (ex.1 hy) hit
      ⟨1-r,r,sub_pos.mpr hr.2,hr.1,sub_add_cancel _ _,rfl⟩).1)
  have finite : V.Finite := (finite_range c.corner).subset diff_subset
  obtain ⟨L,a,b,lo,gap,hi⟩ := geometric_hahn_banach_closed_compact A.convex
    A.closed_of_finiteDimensional (convex_convexHull ℝ _) finite.isCompact_convexHull dis
  have ua : c.corner u ∈ A := subset_affineSpan ℝ _ hu
  refine ⟨L.toLinearMap,?_,?_⟩
  · intro v hv
    change L (c.corner v - c.corner u) = 0
    by_contra ne
    let r := (a - L (c.corner u)) / L (c.corner v - c.corner u)
    have va : c.corner v ∈ A := subset_affineSpan ℝ _ hv
    have h := lo _ (A.smul_vsub_vadd_mem r va ua ua)
    change L (r • (c.corner v - c.corner u) + c.corner u) < a at h
    rw [map_add,map_smul,smul_eq_mul,show r * L (c.corner v - c.corner u) = _ from
      div_mul_cancel₀ _ ne,sub_add_cancel] at h
    exact lt_irrefl _ h
  · intro v hv
    change 0 < L (c.corner v - c.corner u)
    rw [map_sub]
    exact sub_pos.mpr ((lo _ ua).trans (gap.trans (hi _ (subset_convexHull ℝ _
      ⟨mem_range_self v,hv⟩))))

/-- The contact set of a supporting functional. -/
theorem contact_face (u : Corner) (L : X →ₗ[ℝ] ℝ)
    (lo : ∀ v, 0 ≤ L (c.corner v - c.corner u)) :
    ∃ S, Convex ℝ S ∧ IsExtreme ℝ c.body S ∧
      ∀ v, c.corner v ∈ S ↔ L (c.corner v - c.corner u) = 0 := by
  let d := L (c.corner u)
  have weak : c.body ⊆ {x | d ≤ L x} := by
    rw [c.hull]
    apply convexHull_min _ (convex_halfSpace_ge L.isLinear d)
    rintro _ ⟨v,rfl⟩
    exact sub_nonneg.mp ((map_sub L _ _) ▸ lo v)
  refine ⟨c.body ∩ {x | L x = d},c.convex.inter (convex_hyperplane L.isLinear d),
    ⟨inter_subset_left,?_⟩,?_⟩
  · rintro x hx y hy z ⟨_,hz⟩ ⟨a,b,ha,hb,tot,rfl⟩
    change L (a • x + b • y) = d at hz
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
    have mass : a*d + b*d = d := by rw [← add_mul,tot,one_mul]
    have l := mul_le_mul_of_nonneg_left (show d ≤ L x from weak hx) ha.le
    have r := mul_le_mul_of_nonneg_left (show d ≤ L y from weak hy) hb.le
    exact ⟨⟨hx,mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [r,hz,mass]) l)⟩,
      ⟨hy,mul_left_cancel₀ hb.ne' (le_antisymm (by linarith only [l,hz,mass]) r)⟩⟩
  · intro v
    rw [map_sub,sub_eq_zero]
    exact ⟨fun h => h.2,fun h => ⟨c.inside _,h⟩⟩

theorem min_of_neighbors (u : Corner) (L : X →ₗ[ℝ] ℝ)
    (near : ∀ i, 0 ≤ L (c.corner (flip u i) - c.corner u)) :
    ∀ v, 0 ≤ L (c.corner v - c.corner u) := by
  obtain ⟨G,_,strict⟩ := c.expose_at (convex_singleton (c.corner u))
    (isExtreme_singleton.mpr (c.extreme u)) (u:=u) rfl
  have pos (v : Corner) (ne : v ≠ u) : 0 < G (c.corner v - c.corner u) :=
    strict v (fun he => ne (c.injective he))
  let A := {v : Corner | v ≠ u}
  let slope := fun v => L (c.corner v - c.corner u) / G (c.corner v - c.corner u)
  intro w
  by_contra! bad
  have nw : w ≠ u := by rintro rfl; simp at bad
  obtain ⟨v,nv,best⟩ := A.exists_min_image slope (Set.toFinite _) ⟨w,nw⟩
  have neg : slope v < 0 := (best w nw).trans_lt (div_neg_of_neg_of_pos bad (pos w nw))
  let H := L - slope v • G
  have low (x : Corner) : 0 ≤ H (c.corner x - c.corner u) := by
    by_cases ne : x = u
    · simp [ne]
    · exact sub_nonneg.mpr ((le_div_iff₀ (pos x ne)).mp (best x ne))
  obtain ⟨S,cv,ex,hit⟩ := c.contact_face u H low
  have hu := (hit u).mpr (by simp)
  have hv := (hit v).mpr (sub_eq_zero.mpr (div_mul_cancel₀ _ (pos v nv).ne').symm)
  obtain ⟨a,b⟩ := c.face_walk S cv ex u v hu hv
  obtain ⟨i,step⟩ := (by decide : ∀ x y : Corner, y ≠ x →
    ∃ i, flip x i = first x y ∨ flip x i = second x y ∨ flip x i = y) u v nv
  have mem : c.corner (flip u i) ∈ S := by
    rcases step with h|h|h
    · exact h.symm ▸ a
    · exact h.symm ▸ b
    · exact h.symm ▸ hv
  have diff := (by decide : ∀ x j, HexSupport.flip x j ≠ x) u i
  have eq := sub_eq_zero.mp ((hit _).mp mem)
  exact (not_lt.mpr (near i)) (eq.trans_lt (mul_neg_of_neg_of_pos neg (pos _ diff)))

#print axioms cornerHull
#print axioms cornerHull_preimage
#print axioms face_generated
#print axioms face_subcube
#print axioms expose_at
#print axioms contact_face
#print axioms min_of_neighbors
end HexCell
#print axioms Subcube
#print axioms subcube_iff_walk
end PolyHex.Cubical
