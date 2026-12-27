import FanHeight
import HullVertices

/-!
# Comparisons of lower supporting planes

A supporting plane is recorded together with the convex hull of *all*
sites at equality. On that hull the supporting plane dominates every
other lower support. Its equality set with another one is precisely the
intersection of the two projected faces.
-/

namespace PolyHex.Prescribed
open Cubical Set

theorem mix_value (f : X →ᵃ[ℝ] ℝ) (x y : X) {a b : ℝ} (s : a + b = 1) :
    f (a • x + b • y) = a * f x + b * f y := by
  have eq := f.apply_lineMap x y b
  rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,
    show 1 - b = a by linarith only [s],smul_eq_mul,smul_eq_mul] at eq
  exact eq

theorem compare_convex (f g : X →ᵃ[ℝ] ℝ) : Convex ℝ {x | f x ≤ g x} := by
  intro x hx y hy a b ha hb s
  change f _ ≤ g _
  rw [mix_value f x y s,mix_value g x y s]
  exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem strict_mix {f g : X →ᵃ[ℝ] ℝ} {x y z : X} (left : f x < g x)
    (right : f y ≤ g y) (seg : z ∈ openSegment ℝ x y) : f z < g z := by
  obtain ⟨a,b,ha,hb,s,rfl⟩ := seg
  rw [mix_value f x y s,mix_value g x y s]
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left left ha)
    (mul_le_mul_of_nonneg_left right hb.le)

structure Support (V : Set X) (h : X → ℝ) (S : Set X) (f : X →ᵃ[ℝ] ℝ) : Prop where
  low : ∀ x ∈ V, f x ≤ h x
  tight : S = convexHull ℝ {x | x ∈ V ∧ f x = h x}

variable {V S T : Set X} {h : X → ℝ} {f g : X →ᵃ[ℝ] ℝ} {t : Fin 3 → X}

theorem Lower.support (l : Lower V h t f) (gen : Generic V h) :
    Support V h (Tri t) f := by
  refine ⟨l.2.2.1,congrArg (convexHull ℝ) ?_⟩
  refine Subset.antisymm ?_ (fun x hx => gen t f l x hx.1 hx.2)
  rintro _ ⟨i,rfl⟩
  exact ⟨l.2.1 (mem_range_self i),l.2.2.2 i⟩

namespace Support

theorem convex (p : Support V h S f) : Convex ℝ S := by
  rw [p.tight]
  exact convex_convexHull ℝ _

theorem dominates (p : Support V h S f) (q : Support V h T g) :
    ∀ x ∈ S, g x ≤ f x := by
  rw [p.tight]
  have sub : {x | x ∈ V ∧ f x = h x} ⊆ {x | g x ≤ f x} :=
    fun x hx => (q.low x hx.1).trans hx.2.ge
  exact fun _ hx => convexHull_min sub (compare_convex g f) hx

theorem cut (p : Support V h S f) (q : Support V h T g) :
    IsExtreme ℝ S (S ∩ {x | f x ≤ g x}) := by
  refine ⟨inter_subset_left,?_⟩
  intro x hx y hy z hz seg
  refine ⟨⟨hx,show f x ≤ g x from le_of_not_gt ?_⟩,hy,show f y ≤ g y from le_of_not_gt ?_⟩
  · intro a
    exact not_le_of_gt (strict_mix a (p.dominates q y hy) seg) hz.2
  · intro a
    rw [openSegment_symm] at seg
    exact not_le_of_gt (strict_mix a (p.dominates q x hx) seg) hz.2

theorem common (p : Support V h S f) (q : Support V h T g) :
    S ∩ T = S ∩ {x | f x ≤ g x} := by
  refine Subset.antisymm (fun x hx => ⟨hx.1,q.dominates p x hx.2⟩) ?_
  have e := p.cut q
  have c := p.convex.inter (compare_convex f g)
  generalize he : S ∩ {x | f x ≤ g x} = E at e c ⊢
  refine subset_inter e.1 ?_
  rw [p.tight] at e
  rw [PyramidFaces.generated_by_vertices c e]
  apply convexHull_min _ q.convex
  rintro x ⟨⟨hx,eq⟩,hit⟩
  rw [← he] at hit
  have eq' := le_antisymm (q.low x hx) (eq.ge.trans (show f x ≤ g x from hit.2))
  rw [q.tight]
  exact subset_convexHull ℝ _ ⟨hx,eq'⟩

theorem contact (p : Support V h S f) (q : Support V h T g) : IsExtreme ℝ S (S ∩ T) := by
  rw [p.common q]
  exact p.cut q

theorem strict (p : Support V h S f) (q : Support V h T g) {x} (hx : x ∈ S)
    (miss : x ∉ T) : g x < f x := by
  by_contra! hn
  exact miss (((p.common q).symm.subset ⟨hx,hn⟩).2)

end Support

namespace PlanarFan
variable {I : Type} (P : PlanarFan I)

theorem base_tips (i : I) : P.B i = convexHull ℝ (P.tips ∩ P.B i) := by
  rw [P.tips_inter]
  exact HullVertices.eq_hull (P.compact i) (P.convex i)
    (P.tips_finite.subset (fun _ hi => ⟨i,hi⟩))

theorem fan_tips : P.S ⊆ convexHull ℝ P.tips := by
  have sub (i) : P.B i ⊆ convexHull ℝ P.tips := by
    rw [P.base_tips i]
    exact convexHull_mono inter_subset_left
  obtain ⟨x,y,⟨i,hi⟩,⟨j,hj⟩,seg⟩ := P.opposite_exits
  have hv := (convex_convexHull ℝ P.tips).openSegment_subset (sub i hi) (sub j hj) seg
  intro z hz
  obtain ⟨k,hk⟩ := (P.cover z).mp hz
  exact convexHull_min (insert_subset_iff.mpr ⟨hv,sub k⟩) (convex_convexHull ℝ _) hk

theorem base_support (g : P.Guard h) (i) (ne : (P.B i).Nonempty) :
    ∃ f, Support P.tips h (P.B i) f ∧ f P.v = 0 := by
  obtain ⟨u,z,onB,off⟩ := g i ne
  refine ⟨u,⟨?_,(P.base_tips i).trans (congrArg (convexHull ℝ) ?_)⟩,z⟩
  · intro x hx
    by_cases hB : x ∈ P.B i
    · exact (onB x hx hB).le
    · exact (off x hx hB).le
  · exact Subset.antisymm (fun x hx => ⟨hx.1,onB x hx.1 hx.2⟩)
      (fun x hx => ⟨hx.1,by_contra fun m => (off x hx.1 m).ne hx.2⟩)

end PlanarFan

#print axioms mix_value
#print axioms compare_convex
#print axioms strict_mix
#print axioms Lower.support
#print axioms Support.convex
#print axioms Support.dominates
#print axioms Support.cut
#print axioms Support.common
#print axioms Support.contact
#print axioms Support.strict
#print axioms PlanarFan.base_tips
#print axioms PlanarFan.fan_tips
#print axioms PlanarFan.base_support

end PolyHex.Prescribed
