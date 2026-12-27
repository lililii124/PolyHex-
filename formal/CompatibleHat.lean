import HatData
import CompatibleRefinement
import TrianglePlanes

/-!
# A globally consistent piecewise affine nodal function

The local barycentric coordinate is used on every incident tetrahedron.
Equal affine data at the vertices of an intersection suffice for equality
on the entire intersection. This also proves vanishing at the boundary
before the zero extension to the whole ambient space.
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

open scoped Classical

theorem nodal_interpolation {w : Fin 4 → X} (hw : AffineIndependent ℝ w) (v : X) :
    ∃ a : X →ᵃ[ℝ] ℝ, ∀ x ∈ range w, a x = if x = v then 1 else 0 := by
  by_cases h : v ∈ range w
  · obtain ⟨j,rfl⟩ := h
    refine ⟨(TrianglePlanes.L hw j).toAffineMap -
      AffineMap.const ℝ X (TrianglePlanes.d hw j),?_⟩
    rintro _ ⟨i,rfl⟩
    change TrianglePlanes.L hw j (w i) - TrianglePlanes.d hw j = _
    simp only [TrianglePlanes.equation,TrianglePlanes.bary_vertex,hw.injective.eq_iff]
  · refine ⟨AffineMap.const ℝ X 0,fun x hx => ?_⟩
    rw [if_neg (show x ≠ v from fun e => h (e ▸ hx))]
    rfl

theorem affine_on_face {S E : Set X} (ex : IsExtreme ℝ (convexHull ℝ S) E)
    (cv : Convex ℝ E) (a b : X →ᵃ[ℝ] ℝ) (eq : ∀ x ∈ S ∩ E, a x = b x) :
    EqOn a b E := by
  have cuts : S ∩ E ⊆ (a - b) ⁻¹' ({0} : Set ℝ) :=
    fun x h => sub_eq_zero.mpr (eq x h)
  have sub := convexHull_min cuts (Convex.affine_preimage (a-b) (convex_singleton (𝕜 := ℝ) (0:ℝ)))
  rw [← PyramidFaces.generated_by_vertices cv ex] at sub
  exact fun _ hx => sub_eq_zero.mp (sub hx)

variable (t : Compatible Q diag T)

theorem affine_contact (i j : Fin T) (a b : X →ᵃ[ℝ] ℝ)
    (eq : ∀ x ∈ range (t.vertices i) ∩ range (t.vertices j), a x = b x) :
    EqOn a b (Tet (t.vertices i) ∩ Tet (t.vertices j)) := by
  apply affine_on_face (t.contact i j) ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _))
  rintro x ⟨hi,hit⟩
  apply eq x
  refine ⟨hi,?_⟩
  have ext : x ∈ (Tet (t.vertices i)).extremePoints ℝ := by
    rw [Tet,FlagContact.simplex_vertices (t.independent i)]
    exact hi
  exact extremePoints_convexHull_subset ((t.contact j i).extremePoints_subset_extremePoints
    (inter_extremePoints_subset_extremePoints_of_subset inter_subset_right
      ⟨⟨hit.2,hit.1⟩,ext⟩))

theorem affine_boundary (i : Fin T) (a : X →ᵃ[ℝ] ℝ)
    (zero : ∀ x ∈ range (t.vertices i), x ∈ frontier K → a x = 0)
    {x} (hx : x ∈ frontier K) (hi : x ∈ Tet (t.vertices i)) : a x = 0 := by
  obtain ⟨q,hq⟩ := (Q.triangle_skin diag x).mp hx
  have cv : Convex ℝ (Q.triangle diag q) := convex_convexHull ℝ _
  have eq := affine_on_face (t.trace i q) ((convex_convexHull ℝ _).inter cv) a
    (AffineMap.const ℝ X 0) (fun z h => zero z h.1 ((Q.triangle_skin diag z).mpr ⟨q,h.2.2⟩))
  exact eq ⟨hi,hq⟩

theorem hat {v : X} (hv : v ∈ interior K) (mem : ∃ i, v ∈ range (t.vertices i)) :
    Nonempty (t.Hat v) := by
  choose a data using fun i => nodal_interpolation (t.independent i) v
  let f : X → ℝ := fun x => if h : x ∈ K then a ((t.cover x).mp h).choose x else 0
  have on_cell (i) (x) (hx : x ∈ Tet (t.vertices i)) : f x = a i x := by
    have memK := (t.cover x).mpr ⟨i,hx⟩
    unfold f
    rw [dif_pos memK]
    exact t.affine_contact _ i _ _ (fun z h =>
      (data _ z h.1).trans (data i z h.2).symm) ⟨((t.cover x).mp memK).choose_spec,hx⟩
  have values (i x) (hx : x ∈ range (t.vertices i)) :
      f x = if x = v then 1 else 0 :=
    (on_cell i x (subset_convexHull ℝ _ hx)).trans (data i x hx)
  refine ⟨⟨f,?_,?_,?_,fun i => ⟨a i,on_cell i⟩⟩⟩
  · obtain ⟨i,hi⟩ := mem
    rw [values i v hi,if_pos rfl]
  · intro i j ne
    rw [values i _ (mem_range_self j),if_neg ne]
  · intro x hx
    by_cases h : x ∈ K
    · obtain ⟨i,hi⟩ := (t.cover x).mp h
      rw [on_cell i x hi]
      apply t.affine_boundary i _ _ ⟨subset_closure h,hx⟩ hi
      intro z hz bd
      rw [data i z hz,if_neg (show z ≠ v from fun e => bd.2 (e.symm ▸ hv))]
    · exact dif_neg h

#print axioms nodal_interpolation
#print axioms affine_on_face
#print axioms affine_contact
#print axioms affine_boundary
#print axioms hat
end PolyHex.Prescribed.Compatible
