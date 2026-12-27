import OpeningCharts
import Center

/-!
# The marked opening avoids every proper extreme subset

Every point of the reference cap has three strictly positive weights.
Extending a segment in the standard simplex and then projecting gives
the corresponding extension in the physical triangle. This works for
every point of the closed cap, including its boundary.
-/
namespace PolyHex.Aperture
open Set Cubical Prescribed StellarMap

private theorem positive_coeff {w : Fin 3 → ℝ} (hw : w ∈ convexHull ℝ (range coeff)) :
    w ∈ stdSimplex ℝ (Fin 3) ∧ ∀ i, 0 < w i := by
  constructor
  · refine convexHull_min ?_ (convex_stdSimplex ℝ _) hw
    rintro _ ⟨j,rfl⟩
    exact ⟨fun i => (coeff_pos j i).le,coeff_sum j⟩
  · intro i
    let L : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    refine convexHull_min ?_ (convex_halfSpace_gt L.isLinear 0) hw
    rintro _ ⟨j,rfl⟩
    exact coeff_pos j i

theorem cap_extend {t : Fin 3 → X} {z y : X} (hz : z ∈ cap t) (hy : y ∈ Tri t) :
    ∃ w ∈ Tri t, z ∈ openSegment ℝ y w := by
  have eq : evaluate t '' convexHull ℝ (range coeff) = cap t := by
    rw [LinearMap.image_convexHull,← range_comp]
    rfl
  have tri : evaluate t '' stdSimplex ℝ (Fin 3) = Tri t := eval_simplex t
  obtain ⟨p,hp,rfl⟩ := eq.symm.subset hz
  obtain ⟨q,hq,rfl⟩ := tri.symm.subset hy
  obtain ⟨mass,pos⟩ := positive_coeff hp
  obtain ⟨r,hr,a,b,ha,hb,sum,comb⟩ := Center.extend_weights mass pos hq.2
  refine ⟨evaluate t r,tri.subset ⟨r,hr,rfl⟩,a,b,ha,hb,sum,?_⟩
  rw [← map_smul,← map_smul,← map_add,comb]

#print axioms cap_extend
end PolyHex.Aperture

namespace PolyHex.Prescribed.OpeningChart
open Set Cubical
variable {S P E : Set X} {x : X} {u : X → ℝ} (C : OpeningChart S x u)

theorem cap_extend {z y : X} (hz : z ∈ C.cap) (hy : y ∈ S) :
    ∃ w ∈ S, z ∈ openSegment ℝ y w := by
  obtain ⟨p,hp,rfl⟩ := hz
  obtain ⟨q,hq,rfl⟩ := C.image_tri.symm.subset hy
  obtain ⟨r,hr,line⟩ := Aperture.cap_extend hp hq
  refine ⟨_,C.image_tri.subset ⟨r,hr,rfl⟩,?_⟩
  rw [← Projection.image_openSegment (C.positive_on hq) (C.positive_on hr)]
  exact mem_image_of_mem _ line

theorem cap_forces (ex : IsExtreme ℝ S E) (hit : (C.cap ∩ E).Nonempty) : S ⊆ E := by
  obtain ⟨z,hz,he⟩ := hit
  intro y hy
  obtain ⟨w,hw,line⟩ := C.cap_extend hz hy
  exact (ex.2 hy hw he line).1

theorem cap_forces_parent (fac : Facet P S) (ex : IsExtreme ℝ P E)
    (hit : (C.cap ∩ E).Nonempty) : S ⊆ E := by
  obtain ⟨z,hz,he⟩ := hit
  intro y hy
  obtain ⟨w,hw,line⟩ := C.cap_extend hz hy
  have sub := fac.1.2.2.2.1
  exact (ex.2 (sub hy) (sub hw) he line).1

theorem cap_facet_eq (fac : Facet P S) (other : Facet P E)
    (hit : (C.cap ∩ E).Nonempty) : S = E :=
  fac.2 E other.1 (C.cap_forces_parent fac other.1.2.2.2 hit)

#print axioms cap_extend
#print axioms cap_forces
#print axioms cap_forces_parent
#print axioms cap_facet_eq

end PolyHex.Prescribed.OpeningChart
