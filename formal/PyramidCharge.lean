import PyramidCost

/-!
# Cost of re-coning a facet

The apex is strictly inside the solid. On a cone over an opposite
facet, the new boundary vertices therefore form a subset of the
old ones minus the endpoint omitted from the facet. Each newly
inserted base cone has at most three boundary vertices.
-/
namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {z : X}

theorem peak_skin (hz : z ∈ interior K) (V : Set X) :
    skinVertices K (peak z (convexHull ℝ V)) ⊆ V ∩ frontier K := by
  rintro x ⟨ex,bd⟩
  have hit : x ∈ insert z (convexHull ℝ V) := extremePoints_convexHull_subset ex
  rcases hit with e|h
  · exact (bd.2 (e.symm ▸ hz)).elim
  · have sub : convexHull ℝ V ⊆ peak z (convexHull ℝ V) :=
      (subset_insert z _).trans (subset_convexHull ℝ _)
    have old := inter_extremePoints_subset_extremePoints_of_subset sub ⟨h,ex⟩
    exact ⟨extremePoints_convexHull_subset old,bd⟩

theorem base_charge (hz : z ∈ interior K) (Q : Grid K F q) (diag : Fin F → Bool)
    (j : Fin F × Bool) : tetWeight K (peak z (Q.triangle diag j)) ≤ 4 := by
  let w := halfTriple (Q.quad j.1) (diag j.1) j.2
  have hull : Q.triangle diag j = convexHull ℝ (range w) := (half_hull _ _ _).symm
  have ind : AffineIndependent ℝ w := half_independent _ _ _
  have size : (range w).ncard = 3 := by
    rw [← image_univ,ncard_image_of_injective _ ind.injective,ncard_univ,
      Nat.card_eq_fintype_card,Fintype.card_fin]
  rw [tetWeight,hull]
  have le := (ncard_le_ncard ((peak_skin hz (range w)).trans inter_subset_left)
    (finite_range w)).trans size.le
  exact Nat.pow_le_pow_right (n:=2) (i:=_ - 1) (j:=2) (by decide) (by omega)

theorem cone_omits {w : Fin 4 → X} (ind : AffineIndependent ℝ w) (hz : z ∈ interior K)
    (a : Fin 4) :
    skinVertices K (peak z (opposite w a)) ⊆ skinVertices K (Tet w) \ {w a} := by
  rw [tetra_skin K ind]
  intro x hx
  obtain ⟨⟨b,hb,rfl⟩,fr⟩ := peak_skin hz (w '' (univ \ {a})) hx
  exact ⟨⟨mem_range_self b,fr⟩,fun e => hb.2 (ind.injective e)⟩

theorem half_charge {w : Fin 4 → X} (ind : AffineIndependent ℝ w) (hz : z ∈ interior K)
    (a : Fin 4) (ha : w a ∈ frontier K) :
    tetWeight K (peak z (opposite w a)) ≤ 2 ^ ((skinVertices K (Tet w)).ncard - 2) := by
  have fin : (skinVertices K (Tet w)).Finite := by
    rw [tetra_skin K ind]
    exact (finite_range _).inter_of_left _
  have old : w a ∈ skinVertices K (Tet w) := by
    rw [tetra_skin K ind]
    exact ⟨mem_range_self _,ha⟩
  have le := ncard_le_ncard (cone_omits ind hz a) (fin.diff _)
  rw [ncard_diff_singleton_of_mem old fin] at le
  exact Nat.pow_le_pow_right (by decide) (by omega)

namespace Compatible

variable (t : Compatible Q diag T) (f : Fin F) (i : Fin T)

theorem two_skin (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    2 ≤ (skinVertices K (Tet (t.vertices i))).ncard := by
  obtain ⟨a,b,ne,ha,hb⟩ := t.diagonal_vertices f i hi
  have onSkin (k : Fin 4) : (Q.quad f).v k ∈ frontier K :=
    (Q.skin _).mpr ⟨f,((Q.quad f).corners k).1⟩
  rw [tetra_skin K (t.independent i)]
  have sub : {t.vertices i a,t.vertices i b} ⊆ range (t.vertices i) ∩ frontier K :=
    insert_subset ⟨mem_range_self _,ha.symm ▸ onSkin _⟩
      (singleton_subset_iff.mpr ⟨mem_range_self _,hb.symm ▸ onSkin _⟩)
  have bnd := ncard_le_ncard sub ((finite_range _).inter_of_left _)
  rwa [ncard_pair ((t.independent i).injective.ne ne)] at bnd

open scoped Classical in
theorem pair_charge (hz : z ∈ interior K) (hi : Q.diagPoint diag f ∈ Tet (t.vertices i)) :
    (∑ a ∈ Finset.univ.filter (fun a => Q.diagPoint diag f ∉ opposite (t.vertices i) a),
      tetWeight K (peak z (opposite (t.vertices i) a))) ≤ tetWeight K (Tet (t.vertices i)) := by
  let n := (skinVertices K (Tet (t.vertices i))).ncard
  have size : 2 ≤ n := t.two_skin f i hi
  refine le_trans (Finset.sum_le_sum (g:=fun _ => 2 ^ (n-2)) ?_) ?_
  · intro a h
    refine half_charge (t.independent i) hz a ?_
    have onSkin (k : Fin 4) : (Q.quad f).v k ∈ frontier K :=
      (Q.skin _).mpr ⟨f,((Q.quad f).corners k).1⟩
    rcases (t.diagonal_misses f i hi a).mp (Finset.mem_filter.mp h).2 with e|e <;>
      rw [e] <;> exact onSkin _
  · rw [Finset.sum_const,t.diagonal_count f i hi,smul_eq_mul,mul_comm,← Nat.pow_succ]
    change 2 ^ (n-2).succ ≤ 2 ^ (n-1)
    rw [show (n-2).succ = n-1 by omega]

end Compatible

#print axioms peak_skin
#print axioms base_charge
#print axioms cone_omits
#print axioms half_charge
#print axioms Compatible.two_skin
#print axioms Compatible.pair_charge

end PolyHex.Prescribed
