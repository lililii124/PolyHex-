import Puncture
import LocalKernel

/-!
# Separators on the boundary

An open set of local viewpoints joins nearby interior points by a
two-segment path in the interior. Thus a separation of the interior
can have common limit points only where the local kernel fails.
-/
namespace PolyHex.Prescribed
open Set Cubical

private theorem leg_interior {K W : Set X} {y w : X}
    (hy : y ∈ interior K) (wo : IsOpen W) (hw : w ∈ W)
    (see : ∀ z ∈ W, segment ℝ y z ⊆ K) : segment ℝ y w ⊆ interior K := by
  rintro _ ⟨a,b,ha,hb,h,rfl⟩
  by_cases bz : b = 0
  · rw [bz,add_zero] at h
    simpa only [bz,h,one_smul,zero_smul,add_zero] using hy
  let f : X → X := fun v => b⁻¹ • (v - a • y)
  have cf : Continuous f := (continuous_id.sub continuous_const).const_smul _
  have sub : f ⁻¹' W ⊆ K := by
    intro v hv
    exact see _ hv ⟨a,b,ha,hb,h,by
      unfold f
      rw [smul_inv_smul₀ bz,add_comm,sub_add_cancel]⟩
  apply interior_maximal sub (wo.preimage cf)
  rw [mem_preimage]
  unfold f
  rw [add_sub_cancel_left,inv_smul_smul₀ bz]
  exact hw

/-- For regular closed pieces, disjoint traces in the interior already
    imply separation, provided the local kernel fails at finitely many points. -/
theorem frontier_separator
    {K A B : Set X} (d : Domain K) (ac : IsClosed A) (bc : IsClosed B)
    (ar : closure (interior A) = A) (br : closure (interior B) = B)
    (cover : K = A ∪ B) (fin : {x ∈ K | ¬ LocalKernel K x}.Finite)
    (sep : ∀ x ∈ interior K, x ∉ A ∩ B) : A = ∅ ∨ B = ∅ := by
  apply finite_separator d ac bc ar br cover
  apply fin.subset
  rintro x ⟨xa,xb⟩
  have ak : A ⊆ K := cover.symm ▸ (subset_union_left (s := A) (t := B))
  have bk : B ⊆ K := cover.symm ▸ (subset_union_right (s := A) (t := B))
  refine ⟨ak xa,?_⟩
  rintro ⟨U,W,uo,xu,wo,xw,see⟩
  obtain ⟨w,_,hw⟩ := mem_closure_iff.mp xw U uo xu
  have leg {S : Set X} (sk : S ⊆ K) (reg : closure (interior S) = S) (xs : x ∈ S) :
      ∃ y ∈ S, segment ℝ y w ⊆ interior K := by
    obtain ⟨y,yu,ys⟩ := mem_closure_iff.mp
      (reg.symm ▸ xs : x ∈ closure (interior S)) U uo xu
    exact ⟨y,interior_subset ys,leg_interior (interior_mono sk ys) wo hw
      (see y ⟨yu,sk (interior_subset ys)⟩)⟩
  obtain ⟨y,ya,left⟩ := leg ak ar xa
  obtain ⟨z,zb,right⟩ := leg bk br xb
  have pc := IsPreconnected.union w (right_mem_segment ℝ y w) (right_mem_segment ℝ z w)
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected
  have sub := union_subset left right
  obtain ⟨p,hp,hb⟩ := isPreconnected_closed_iff.mp pc A B ac bc
    (sub.trans (interior_subset.trans cover.subset))
    ⟨y,Or.inl (left_mem_segment _ _ _),ya⟩ ⟨z,Or.inr (left_mem_segment _ _ _),zb⟩
  exact sep p (sub hp) hb

#print axioms leg_interior
#print axioms frontier_separator
end PolyHex.Prescribed
