import BeltProfile

/-!
# The eight-point hull of a belt cell

At fixed direction the radial profile maps linearly to the cell.
At fixed scale and height a segment of rim points gives a segment in
the cell. Positivity of the scales makes the full sweep convex.
-/
namespace PolyHex.Reflection
open Set
noncomputable section
variable {ι : Type*} (P : Supports ι)

def beltBody (E : Set Plane) : Set Point := sector P E ∪ mirror '' sector P E

def beltLift (v : Plane) : ℝ × ℝ →ₗ[ℝ] Point where
  toFun z := (z.1 • v,z.2)
  map_add' z w := by simp [add_smul]
  map_smul' a z := by simp [smul_smul]

def beltPoint (v : Plane) : Fin 4 → Point := beltLift v ∘ beltProfile P

theorem beltPoint_apply (v : Plane) (i : Fin 4) :
    beltPoint P v i = ((beltProfile P i).1 • v,(beltProfile P i).2) := rfl

theorem beltBody_iff {E : Set Plane} (x : Plane) (y : ℝ) :
    (x,y) ∈ beltBody P E ↔ ∃ v ∈ E, ∃ t, (t,y) ∈ beltDomain P ∧ t • v = x := by
  constructor
  · rintro (⟨hy,_,v,hv,t,ht,e⟩ | ⟨⟨z,w⟩,⟨hw,_,v,hv,t,ht,e⟩,eq⟩)
    · refine ⟨v,hv,t,(beltDomain_iff P t y).mpr ?_,e⟩
      rw [abs_of_nonneg hy]
      exact ht
    · change (z,-w) = (x,y) at eq
      cases eq
      refine ⟨v,hv,t,(beltDomain_iff P t (-w)).mpr ?_,e⟩
      rw [abs_neg,abs_of_nonneg hw]
      exact ht
  · rintro ⟨v,hv,t,ht,e⟩
    have bound := beltDomain_height P ht
    have level := (beltDomain_iff P t y).mp ht
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy] at level bound
      exact Or.inl ⟨hy,bound,v,hv,t,level,e⟩
    · rw [abs_of_nonpos hy] at level bound
      exact Or.inr ⟨(x,-y),⟨neg_nonneg.mpr hy,bound,v,hv,t,level,e⟩,by simp [mirror]⟩

theorem beltBody_convex {E : Set Plane} (cv : Convex ℝ E) : Convex ℝ (beltBody P E) := by
  rintro ⟨x,y⟩ hx ⟨z,w⟩ hz a b ha hb one
  obtain ⟨v,hv,t,ht,rfl⟩ := (beltBody_iff P x y).mp hx
  obtain ⟨u,hu,s,hs,rfl⟩ := (beltBody_iff P z w).mp hz
  obtain ⟨q,hq,eq⟩ := cv.exists_mem_add_smul_eq hv hu
    (mul_nonneg ha (beltDomain_pos P ht).le) (mul_nonneg hb (beltDomain_pos P hs).le)
  refine (beltBody_iff P _ _).mpr ⟨q,hq,a*t+b*s,beltDomain_convex P ht hs ha hb one,?_⟩
  change (a*t+b*s) • q = a • (t • v) + b • (s • u)
  rwa [smul_smul,smul_smul]

theorem belt_slice (v : Plane) :
    beltLift v '' beltDomain P = convexHull ℝ (range (beltPoint P v)) := by
  rw [beltDomain_hull,LinearMap.image_convexHull,beltPoint,range_comp]

theorem belt_singleton (v : Plane) :
    beltBody P {v} = convexHull ℝ (range (beltPoint P v)) := by
  rw [← belt_slice]
  ext ⟨x,y⟩
  rw [beltBody_iff]
  constructor
  · rintro ⟨u,hu,t,ht,rfl⟩
    obtain rfl := mem_singleton_iff.mp hu
    exact ⟨(t,y),ht,rfl⟩
  · rintro ⟨⟨t,w⟩,ht,eq⟩
    change (t • v,w) = (x,y) at eq
    cases eq
    exact ⟨v,rfl,t,ht,rfl⟩

theorem beltPoint_mem {E : Set Plane} {v : Plane} (hv : v ∈ E) (i : Fin 4) :
    beltPoint P v i ∈ beltBody P E :=
  (beltBody_iff P _ _).mpr ⟨v,hv,_,beltProfile_mem P i,rfl⟩

theorem belt_hull (v w : Plane) :
    beltBody P (segment ℝ v w) = convexHull ℝ (range (beltPoint P v) ∪ range (beltPoint P w)) := by
  refine Subset.antisymm ?_ (convexHull_min (union_subset
    (range_subset_iff.mpr (beltPoint_mem P (left_mem_segment ℝ v w)))
    (range_subset_iff.mpr (beltPoint_mem P (right_mem_segment ℝ v w))))
    (beltBody_convex P (convex_segment _ _)))
  rintro ⟨x,y⟩ h
  obtain ⟨_,⟨a,b,ha,hb,one,rfl⟩,t,ht,rfl⟩ := (beltBody_iff P x y).mp h
  have atEnd (u : Plane) : (t • u,y) ∈ convexHull ℝ (range (beltPoint P u)) :=
    (belt_slice P u).subset ⟨(t,y),ht,rfl⟩
  have hit := (convex_convexHull ℝ (range (beltPoint P v) ∪ range (beltPoint P w)))
    (convexHull_mono subset_union_left (atEnd v))
    (convexHull_mono subset_union_right (atEnd w)) ha hb one
  change (a • (t • v) + b • (t • w),a*y + b*y) ∈ _ at hit
  rwa [smul_comm a t,smul_comm b t,← smul_add,← add_mul,one,one_mul] at hit

#print axioms beltBody
#print axioms beltLift
#print axioms beltPoint
#print axioms beltPoint_apply
#print axioms beltBody_iff
#print axioms beltBody_convex
#print axioms belt_slice
#print axioms belt_singleton
#print axioms beltPoint_mem
#print axioms belt_hull
end
end PolyHex.Reflection
