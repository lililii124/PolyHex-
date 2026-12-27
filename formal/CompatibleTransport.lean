import TriBudget

/-!
# Piecewise affine transport of a compatible tetrahedralization

An ambient homeomorphism fixing the exterior and the full frontier
may move interior vertices. If its restrictions to the original
closed tetrahedra are affine isomorphisms, the same indexing gives a
compatible triangulation with exactly the same prescribed skin.
-/
namespace PolyHex.Prescribed.Compatible
open Set Cubical
variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}

private theorem image_extreme (a : X →ᵃ[ℝ] X) (inj : Function.Injective a)
    {S V : Set X} (ex : IsExtreme ℝ S V) :
    IsExtreme ℝ (a '' S) (a '' V) := by
  refine ⟨image_mono ex.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ line
  rw [openSegment_eq_image_lineMap] at line
  obtain ⟨c,hc,eq⟩ := line
  have mem : z ∈ openSegment ℝ x y := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨c,hc,inj ((a.apply_lineMap x y c).trans eq)⟩
  obtain ⟨left,right⟩ := ex.2 hx hy hz mem
  exact ⟨mem_image_of_mem _ left,mem_image_of_mem _ right⟩

private theorem move_extreme (f : X ≃ₜ X) {S V : Set X} (ex : IsExtreme ℝ S V)
    (aff : ∃ a : X ≃ᵃ[ℝ] X, EqOn f a S) :
    IsExtreme ℝ (f '' S) (f '' V) := by
  obtain ⟨a,eq⟩ := aff
  rw [eq.image_eq,(eq.mono ex.1).image_eq]
  exact image_extreme a.toAffineMap a.injective ex

private theorem keeps_mem (f : X ≃ₜ X) (fixed : EqOn f id (interior K)ᶜ) (x : X) :
    f x ∈ K ↔ x ∈ K := by
  have outside (y) (hy : y ∉ K) : f y = y :=
    fixed (show y ∈ (interior K)ᶜ from fun h => hy (interior_subset h))
  constructor
  · intro h
    by_contra no
    exact no ((outside x no) ▸ h)
  · intro h
    by_contra no
    have eq := f.injective (outside (f x) no)
    exact no (eq.symm ▸ h)

private theorem data (f : X ≃ₜ X) (v : Fin 4 → X) (ind : AffineIndependent ℝ v)
    (aff : ∃ a : X ≃ᵃ[ℝ] X, EqOn f a (Tet v)) :
    AffineIndependent ℝ (f ∘ v) ∧ f '' Tet v = Tet (f ∘ v) ∧
    ∀ j, f '' opposite v j = opposite (f ∘ v) j := by
  obtain ⟨a,e⟩ := aff
  have eq : f ∘ v = a.toAffineMap ∘ v :=
    funext fun j => e (subset_convexHull ℝ _ (mem_range_self j))
  rw [eq]
  refine ⟨ind.map' a.toAffineMap a.injective,?_,?_⟩
  · rw [e.image_eq,Tet,Tet,range_comp]
    exact a.toAffineMap.image_convexHull _
  · intro j
    rw [(e.mono (opposite_facet ind j).1.2.2.2.1).image_eq,opposite,opposite]
    exact (a.toAffineMap.image_convexHull _).trans (by rw [image_image]; rfl)

theorem transport (t : Compatible Q diag T) (f : X ≃ₜ X)
    (fixed : EqOn f id (interior K)ᶜ)
    (aff : ∀ i, ∃ a : X ≃ᵃ[ℝ] X, EqOn f a (Tet (t.vertices i))) :
    ∃ t' : Compatible Q diag T, ∀ i, t'.vertices i = f ∘ t.vertices i := by
  have info i := data f (t.vertices i) (t.independent i) (aff i)
  have on_skin (S : Set X) (sub : S ⊆ frontier K) (i : Fin T) :
      Facet (Tet (f ∘ t.vertices i)) S ↔ Facet (Tet (t.vertices i)) S := by
    have identity : f '' S = S := (fixed.mono (show S ⊆ (interior K)ᶜ from
      fun _ h => (sub h).2)).image_eq.trans (image_id S)
    rw [tet_facet_iff (info i).1,tet_facet_iff (t.independent i)]
    have test (j) : opposite (f ∘ t.vertices i) j = S ↔ opposite (t.vertices i) j = S := by
      rw [← (info i).2.2 j]
      exact ⟨fun h => image_injective.mpr f.injective (h.trans identity.symm),
        fun h => (congrArg (image f) h).trans identity⟩
    simp only [test]
  refine ⟨{
    vertices := fun i => f ∘ t.vertices i
    independent := fun i => (info i).1
    nodup := ?_
    cover := ?_
    contact := ?_
    skin := ?_ },fun _ => rfl⟩
  · intro i j h
    exact t.nodup (image_injective.mpr f.injective
      ((info i).2.1.trans (h.trans (info j).2.1.symm)))
  · intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [keeps_mem f fixed,t.cover]
    apply exists_congr
    intro i
    rw [← (info i).2.1]
    exact ⟨fun h => mem_image_of_mem _ h,
      fun ⟨z,hz,e⟩ => (f.injective e) ▸ hz⟩
  · intro i j
    rw [← (info i).2.1,← (info j).2.1,← image_inter f.injective]
    exact move_extreme f (t.contact i j) (aff i)
  · intro S
    rw [← t.skin]
    exact ⟨fun h => ⟨(exists_congr (on_skin S h.2)).mp h.1,h.2⟩,
      fun h => ⟨(exists_congr (on_skin S h.2)).mpr h.1,h.2⟩⟩

#print axioms transport
end PolyHex.Prescribed.Compatible
