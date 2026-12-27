import LowerDual
import NoncollinearSites

/-!
# Full lower faces above all points, including the boundary

Among support planes whose tight points contain x in their convex hull,
choose a maximal set of tight points. Any point outside their affine
span gives a direction in which to rotate the plane until the next
constraint becomes tight, contradicting maximality. This argument
also works when x is itself a vertex or lies on a shared edge.
-/
namespace PolyHex.Prescribed
open Set Cubical

namespace LowerDual
variable {V A : Set X} {x : X}

theorem rise (ne : A.Nonempty) (miss : x ∉ affineSpan ℝ A) :
    ∃ d : Form, 0 < d x ∧ ∀ a ∈ A, d a = 0 := by
  let U := affineSpan ℝ A
  obtain ⟨L,c,low,high⟩ := geometric_hahn_banach_closed_point
    U.convex U.closed_of_finiteDimensional miss
  obtain ⟨p,hp⟩ := ne
  have pu : p ∈ U := subset_affineSpan ℝ A hp
  refine ⟨L.toLinearMap.toAffineMap - AffineMap.const ℝ X (L p),
    sub_pos.mpr ((low p pu).trans high),?_⟩
  intro a ha
  change L a - L p = 0
  by_contra diff
  let r := (c-L p) / (L a - L p)
  have au : a ∈ U := subset_affineSpan ℝ A ha
  have h := low _ (U.smul_vsub_vadd_mem r au pu pu)
  change L (r • (a-p) + p) < c at h
  rw [map_add,map_smul,map_sub,smul_eq_mul] at h
  have e : r * (L a - L p) = c - L p := div_mul_cancel₀ _ diff
  rw [e,sub_add_cancel] at h
  exact lt_irrefl _ h

theorem full_support (fin : V.Finite) (h : X → ℝ) (hx : x ∈ convexHull ℝ V) :
    ∃ f, Under V h f ∧ x ∈ convexHull ℝ (Tight V h f) ∧
      affineSpan ℝ (Tight V h f) = affineSpan ℝ V := by
  let F : Set (Set X) :=
    {A | ∃ f, Under V h f ∧ x ∈ convexHull ℝ A ∧ Tight V h f = A}
  have sub : F ⊆ 𝒫 V := by
    rintro _ ⟨_,_,_,rfl⟩
    exact tight_sub
  obtain ⟨g,hg,xg⟩ := support fin h hx
  obtain ⟨A,⟨f,hf,xa,rfl⟩,maximal⟩ := Set.Finite.exists_maximal_wrt id F
    (fin.powerset.subset sub) ⟨Tight V h g,g,hg,xg,rfl⟩
  refine ⟨f,hf,xa,le_antisymm (affineSpan_mono ℝ tight_sub) (affineSpan_le.mpr ?_)⟩
  intro y hy
  by_contra miss
  obtain ⟨d,pos,vanish⟩ := rise (convexHull_nonempty_iff.mp ⟨x,xa⟩) miss
  obtain ⟨p,hp,_,⟨a,new,old⟩,keep⟩ := move fin (subset_convexHull ℝ V hy) hf pos
    (fun b hb => (vanish b hb).le)
  have inc : Tight V h f ⊆ Tight V h p := fun b hb => keep b hb (vanish _ hb)
  have hit : Tight V h p ∈ F := ⟨p,hp,convexHull_mono inc xa,rfl⟩
  have eq : Tight V h f = Tight V h p := maximal _ hit inc
  exact old (eq.symm.subset new)

theorem full_noncollinear (fin : V.Finite) (full : ¬ Collinear ℝ V) (h : X → ℝ)
    (hx : x ∈ convexHull ℝ V) :
    ∃ f, Under V h f ∧ x ∈ convexHull ℝ (Tight V h f) ∧ ¬ Collinear ℝ (Tight V h f) := by
  obtain ⟨f,hf,xa,eq⟩ := full_support fin h hx
  refine ⟨f,hf,xa,?_⟩
  rw [collinear_iff_finrank_le_one, ← direction_affineSpan, eq, direction_affineSpan,
    ← collinear_iff_finrank_le_one]
  exact full

#print axioms rise
#print axioms full_support
#print axioms full_noncollinear

end LowerDual

/-- Every point of the convex hull is covered by a lower triangle.
    Genericity ensures that a support plane through three noncollinear
    sites contains no further site. -/
theorem lower_cover {V : Set X} (fin : V.Finite) (full : ¬ Collinear ℝ V)
    (h : X → ℝ) (gen : Generic V h) {x : X} (hx : x ∈ convexHull ℝ V) :
    ∃ t f, Lower V h t f ∧ x ∈ Tri t := by
  obtain ⟨f,hf,xa,active⟩ := LowerDual.full_noncollinear fin full h hx
  obtain ⟨t,hi,sub⟩ := three_sites active
  have lower : Lower V h t f :=
    ⟨hi,sub.trans LowerDual.tight_sub,hf,fun i => (sub (mem_range_self i)).2⟩
  have back : LowerDual.Tight V h f ⊆ range t := fun y hy => gen t f lower y hy.1 hy.2
  exact ⟨t,f,lower,convexHull_mono back xa⟩

#print axioms lower_cover

end PolyHex.Prescribed
