import TileData

/-!
# Soundness of the integer separation check

A separating plane cuts out an extreme set on either side. The generators
on the plane are shared actual vertices, so the whole extreme set is
contained in the other tetrahedron. The strict witness excludes duplicates.
-/
namespace PolyHex.TileCert.Plane
open Set Cubical Prescribed

private theorem one_side {a b : Fin 4 → X} (L : X →ₗ[ℝ] ℝ) (d : ℝ)
    (left : ∀ i, L (a i) < d ∨ (L (a i) = d ∧ a i ∈ range b))
    (right : ∀ i, d ≤ L (b i)) :
    IsExtreme ℝ (Tet a) (Tet a ∩ Tet b) ∧ Tet b ⊆ {x | d ≤ L x} := by
  have hi : Tet a ⊆ {x | L x ≤ d} := by
    apply convexHull_min _ (convex_halfSpace_le L.isLinear d)
    rintro _ ⟨i,rfl⟩
    exact (left i).elim (fun h => h.le) (fun h => h.1.le)
  have lo : Tet b ⊆ {x | d ≤ L x} := by
    apply convexHull_min _ (convex_halfSpace_ge L.isLinear d)
    rintro _ ⟨i,rfl⟩
    exact right i
  have face : IsExtreme ℝ (Tet a) (Tet a ∩ {x | L x = d}) := by
    refine ⟨inter_subset_left,?_⟩
    rintro x hx y hy z ⟨_,hz⟩ ⟨u,v,hu,hv,mass,rfl⟩
    change L (u • x + v • y) = d at hz
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
    have eq : u * d + v * d = d := by rw [← add_mul,mass,one_mul]
    have ax := mul_le_mul_of_nonneg_left (show L x ≤ d from hi hx) hu.le
    have by' := mul_le_mul_of_nonneg_left (show L y ≤ d from hi hy) hv.le
    exact ⟨⟨hx,mul_left_cancel₀ hu.ne' (le_antisymm ax (by linarith only [hz,eq,by']))⟩,
      ⟨hy,mul_left_cancel₀ hv.ne' (le_antisymm by' (by linarith only [hz,eq,ax]))⟩⟩
  have sub : Tet a ∩ {x | L x = d} ⊆ Tet b := by
    have cv := (convex_convexHull ℝ (range a)).inter (convex_hyperplane L.isLinear d)
    rw [Tet,PyramidFaces.generated_by_vertices cv face]
    apply convexHull_mono
    rintro _ ⟨⟨i,rfl⟩,_,eq⟩
    exact ((left i).resolve_left (fun h => h.ne eq)).2
  have eq : Tet a ∩ Tet b = Tet a ∩ {x | L x = d} :=
    Subset.antisymm (fun _ hx => ⟨hx.1,le_antisymm (hi hx.1) (lo hx.2)⟩)
      (subset_inter inter_subset_left sub)
  rw [eq]
  exact ⟨face,lo⟩

theorem split_sound (L : Plane) {a b : Block} {k : ℤ} (hk : 0 < k)
    (h : L.split a b = true) :
    IsExtreme ℝ (Tet (a.real k)) (Tet (a.real k) ∩ Tet (b.real k)) ∧
    IsExtreme ℝ (Tet (b.real k)) (Tet (b.real k) ∩ Tet (a.real k)) ∧
    Tet (a.real k) ≠ Tet (b.real k) := by
  simp only [split,Bool.and_eq_true,Block.all_iff,Block.any_iff,Bool.or_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb⟩,i,strict⟩ := h
  have left (j : Fin 4) :
      L.cut (a.real k j) < L.rhs k ∨
        (L.cut (a.real k j) = L.rhs k ∧ a.real k j ∈ range (b.real k)) := by
    rw [a.at_get]
    rcases ha j with neg|⟨eq,hit⟩
    · exact Or.inl (L.lt hk neg)
    · exact Or.inr ⟨L.zero eq,b.has_mem hit k⟩
  have right (j : Fin 4) :
      L.rhs k < L.cut (b.real k j) ∨
        (L.cut (b.real k j) = L.rhs k ∧ b.real k j ∈ range (a.real k)) := by
    rw [b.at_get]
    rcases hb j with pos|⟨eq,hit⟩
    · exact Or.inl (L.gt hk pos)
    · exact Or.inr ⟨L.zero eq,a.has_mem hit k⟩
  obtain ⟨first,above⟩ := one_side L.cut (L.rhs k) left
    (fun j => (right j).elim (fun h => h.le) (fun h => h.1.ge))
  refine ⟨first,(one_side (-L.cut) (-L.rhs k) ?_ ?_).1,?_⟩
  · intro j
    rcases right j with lt|⟨eq,mem⟩
    · exact Or.inl (neg_lt_neg lt)
    · exact Or.inr ⟨congrArg Neg.neg eq,mem⟩
  · intro j
    exact neg_le_neg ((left j).elim (fun h => h.le) (fun h => h.1.le))
  · intro eq
    have hit : a.real k i ∈ Tet (b.real k) :=
      eq.subset (subset_convexHull ℝ _ (mem_range_self _))
    rw [a.at_get] at hit
    exact not_le_of_gt (L.lt hk strict) (above hit)

#print axioms one_side
#print axioms split_sound
end PolyHex.TileCert.Plane
