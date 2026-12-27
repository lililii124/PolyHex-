import MirrorTetBase

/-!
# Barycentric coordinates of the full and upper tetrahedra

Only the height of the fourth vertex changes. The equations for the
horizontal coordinates and for the total mass are identical.
-/
namespace PolyHex.MirrorTet
open Set Cubical Prescribed Reflection TrianglePlanes
noncomputable section

private theorem frame_weights (t : ℝ)
    (h : AffineIndependent ℝ ![i,j,u,(![0,1,t] : X)]) (z : Point) :
    let w := bary h (flat z)
    w 0 = (1 - z.1 1 - 2*z.1 0)/4 ∧ w 1 = (1 - z.1 1 + 2*z.1 0)/4 ∧
    w 2 + w 3 = (1 + z.1 1)/2 ∧ w 2 + w 3*t = z.2 := by
  let w := bary h (flat z)
  have total : w 0 + w 1 + w 2 + w 3 = 1 := by
    rw [← Fin.sum_univ_four]
    exact mass h (flat z)
  have eq := evaluation h (flat z)
  rw [StellarMap.evaluate_apply,Fin.sum_univ_four] at eq
  have x : w 0 * -1 + w 1 * 1 + w 2 * 0 + w 3 * 0 = z.1 0 := congrFun eq 0
  have y : w 0 * -1 + w 1 * -1 + w 2 * 1 + w 3 * 1 = z.1 1 := congrFun eq 1
  have ht : w 0 * 0 + w 1 * 0 + w 2 * 1 + w 3 * t = z.2 := congrFun eq 2
  exact ⟨show w 0 = _ by linarith only [x,y,total],
    show w 1 = _ by linarith only [x,y,total],
    show w 2 + w 3 = _ by linarith only [y,total],
    show w 2 + w 3*t = _ by linarith only [ht]⟩

theorem full_weights (z : Point) :
    bary indep (flat z) = ![(1 - z.1 1 - 2*z.1 0)/4,(1 - z.1 1 + 2*z.1 0)/4,
      (1 + z.1 1 + 2*z.2)/4,(1 + z.1 1 - 2*z.2)/4] := by
  obtain ⟨a,b,c,d⟩ := frame_weights (-1) indep z
  have x : bary indep (flat z) 2 = (1 + z.1 1 + 2*z.2)/4 := by linarith! only [c,d]
  have y : bary indep (flat z) 3 = (1 + z.1 1 - 2*z.2)/4 := by linarith! only [c,d]
  funext k
  fin_cases k
  · exact a
  · exact b
  · exact x
  · exact y

theorem half_weights (z : Point) :
    bary half_indep (flat z) = ![(1 - z.1 1 - 2*z.1 0)/4,(1 - z.1 1 + 2*z.1 0)/4,
      z.2,(1 + z.1 1 - 2*z.2)/2] := by
  obtain ⟨a,b,c,d⟩ := frame_weights 0 half_indep z
  have x : bary half_indep (flat z) 2 = z.2 := by linarith! only [d]
  have y : bary half_indep (flat z) 3 = (1 + z.1 1 - 2*z.2)/2 := by linarith! only [c,d]
  funext k
  fin_cases k
  · exact a
  · exact b
  · exact x
  · exact y

theorem mem_tet_bary {V : Fin 4 → X} (h : AffineIndependent ℝ V) (x : X) :
    x ∈ Tet V ↔ ∀ k, 0 ≤ bary h x k := by
  rw [Tet,← image_univ,face_test h]
  simp [← equation h,sub_nonneg]

theorem mem_subface {V : Fin 4 → X} (h : AffineIndependent ℝ V) (x : X) (S : Set (Fin 4)) :
    x ∈ convexHull ℝ (V '' S) ↔ x ∈ Tet V ∧ ∀ k ∉ S, bary h x k = 0 := by
  rw [face_test h,mem_tet_bary h]
  simp only [← equation h,sub_nonneg,sub_eq_zero]

private theorem nonneg_four (a b c d : ℝ) :
    (∀ k, 0 ≤ ![a,b,c,d] k) ↔ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d := by
  refine ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩,?_⟩
  rintro ⟨ha,hb,hc,hd⟩ k
  fin_cases k
  · exact ha
  · exact hb
  · exact hc
  · exact hd

theorem full_mem (z : Point) : flat z ∈ Tet vertices ↔ z ∈ solid P := by
  rw [mem_tet_bary indep,full_weights,nonneg_four,mem_solid]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    have bound : |z.2| ≤ (1 + z.1 1)/2 :=
      abs_le.mpr ⟨by linarith only [hc],by linarith only [hd]⟩
    exact ⟨by linarith only [bound],by linarith only [hb],by linarith only [ha]⟩
  · rintro ⟨hz,hb,ha⟩
    have bound := abs_le.mp (show |z.2| ≤ (1 + z.1 1)/2 by linarith only [hz])
    exact ⟨by linarith only [ha],by linarith only [hb],
      by linarith only [bound.1],by linarith only [bound.2]⟩

theorem half_mem (z : Point) : flat z ∈ Tet halfVertices ↔ z ∈ upper P := by
  rw [mem_tet_bary half_indep,half_weights,nonneg_four,mem_upper]
  constructor
  · rintro ⟨ha,hb,hc,hd⟩
    exact ⟨hc,by linarith only [hd],by linarith only [hb],by linarith only [ha]⟩
  · rintro ⟨hc,hd,hb,ha⟩
    exact ⟨by linarith only [ha],by linarith only [hb],hc,by linarith only [hd]⟩

theorem solid_eq : flat '' solid P = Tet vertices := by
  ext x
  obtain ⟨z,rfl⟩ := flat.surjective x
  rw [flat.injective.mem_set_image,full_mem]

theorem upper_eq : flat '' upper P = Tet halfVertices := by
  ext x
  obtain ⟨z,rfl⟩ := flat.surjective x
  rw [flat.injective.mem_set_image,half_mem]

#print axioms full_weights
#print axioms half_weights
#print axioms mem_tet_bary
#print axioms mem_subface
#print axioms full_mem
#print axioms half_mem
#print axioms solid_eq
#print axioms upper_eq

end
end PolyHex.MirrorTet
