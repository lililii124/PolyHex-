import BeltHex

/-!
# Contact between reflected belt cells

A support tight at the midpoint of a rim edge is tight at both
endpoints. Its positive level rules out proportional endpoints.
On the belt, each horizontal position determines a unique rim point
and scale. In an open segment the scales vary affinely, and the rim
points are combined with weights multiplied by their positive scales.
-/
namespace PolyHex.Reflection
open Set
noncomputable section
variable {ι : Type*} (P : Supports ι)

theorem rim_independent {v w : Plane} (he : segment ℝ v w ⊆ rim P) (ne : v ≠ w) :
    LinearIndependent ℝ ![v,w] := by
  have hv := he (left_mem_segment ℝ v w)
  have hw := he (right_mem_segment ℝ v w)
  have mid := he (show (1/2:ℝ) • v + (1/2:ℝ) • w ∈ segment ℝ v w from
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩)
  obtain ⟨i,hit⟩ := mid.2
  have lo := hv.1.2 i
  have hi := hw.1.2 i
  simp only [mul_zero,add_zero,map_add,map_smul,smul_eq_mul] at lo hi hit
  have left : P.n i v = P.c i := by linarith only [hit,lo,hi]
  have right : P.n i w = P.c i := by linarith only [hit,lo,hi]
  have pos : 0 < P.c i := (mul_nonneg P.pos.le (P.up i)).trans_lt (P.inside i)
  rw [linearIndependent_fin2]
  change w ≠ 0 ∧ ∀ a : ℝ, a • w ≠ v
  constructor
  · intro eq
    rw [eq,map_zero] at right
    exact pos.ne right
  · intro a eq
    have val := congrArg (P.n i) eq
    rw [map_smul,smul_eq_mul,left,right] at val
    have one := mul_right_cancel₀ pos.ne' (val.trans (one_mul _).symm)
    rw [one,one_smul] at eq
    exact ne eq.symm

private theorem transport_extreme {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : V ≃ₗ[ℝ] W) {A B : Set V} (h : IsExtreme ℝ A B) :
    IsExtreme ℝ (f '' A) (f '' B) := by
  refine ⟨image_mono h.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ ⟨a,b,ha,hb,one,eq⟩
  have line : z ∈ openSegment ℝ x y :=
    ⟨a,b,ha,hb,one,f.injective (by rw [map_add,map_smul,map_smul,eq])⟩
  obtain ⟨a',b'⟩ := h.2 hx hy hz line
  exact ⟨mem_image_of_mem _ a',mem_image_of_mem _ b'⟩

theorem flat_extreme {A B : Set Point} (h : IsExtreme ℝ A B) :
    IsExtreme ℝ (flat '' A) (flat '' B) := transport_extreme flat h

theorem flip_extreme {A B : Set Point} (h : IsExtreme ℝ A B) :
    IsExtreme ℝ (mirror '' A) (mirror '' B) := transport_extreme flip h

def beltSweep (E : Set Plane) (D : Set (ℝ × ℝ)) : Set Point :=
  {z | ∃ v ∈ E, ∃ t, (t,z.2) ∈ D ∧ t • v = z.1}

theorem beltBody_eq (E : Set Plane) : beltBody P E = beltSweep E (beltDomain P) := by
  ext ⟨x,y⟩
  exact beltBody_iff P x y

variable [Fintype ι] [Nonempty ι] {E T : Set Plane}

theorem rim_scale_unique {a b : ℝ} {v w : Plane} (ha : 0 < a) (hb : 0 < b)
    (hv : v ∈ rim P) (hw : w ∈ rim P) (e : a • v = b • w) : a = b ∧ v = w := by
  have scale : a = b := ((radial_iff P _ ha).mpr ⟨v,hv,e⟩).symm.trans
    ((radial_iff P _ hb).mpr ⟨w,hw,rfl⟩)
  subst b
  exact ⟨rfl,smul_right_injective Plane ha.ne' e⟩

theorem belt_inter (hE : E ⊆ rim P) (hT : T ⊆ rim P) :
    beltBody P E ∩ beltBody P T = beltBody P (E ∩ T) := by
  rw [beltBody_eq,beltBody_eq,beltBody_eq]
  ext z
  constructor
  · rintro ⟨⟨v,hv,a,ha,ea⟩,w,hw,b,hb,eb⟩
    have eq := rim_scale_unique P (beltDomain_pos P ha) (beltDomain_pos P hb)
      (hE hv) (hT hw) (ea.trans eb.symm)
    exact ⟨v,⟨hv,eq.2.symm ▸ hw⟩,a,ha,ea⟩
  · rintro ⟨v,⟨hv,hw⟩,a,ha,ea⟩
    exact ⟨⟨v,hv,a,ha,ea⟩,v,hw,a,ha,ea⟩

theorem beltSweep_extreme {D : Set (ℝ × ℝ)} (hE : E ⊆ rim P) (cv : Convex ℝ E)
    (ex : IsExtreme ℝ E T) (cut : IsExtreme ℝ (beltDomain P) D) :
    IsExtreme ℝ (beltBody P E) (beltSweep T D) := by
  rw [beltBody_eq]
  constructor
  · rintro _ ⟨v,hv,t,ht,eq⟩
    exact ⟨v,ex.1 hv,t,cut.1 ht,eq⟩
  rintro x ⟨v,hv,t,ht,ev⟩ y ⟨w,hw,s,hs,ew⟩ z hz ⟨a,b,ha,hb,one,rfl⟩
  obtain ⟨u,hu,k,hk,eu⟩ := hz
  let c := a*t + b*s
  have av := mul_pos ha (beltDomain_pos P ht)
  have bw := mul_pos hb (beltDomain_pos P hs)
  have pos : 0 < c := add_pos av bw
  have sum : a*t/c + b*s/c = 1 := by rw [← add_div]; exact div_self pos.ne'
  have line := cv hv hw (div_pos av pos).le (div_pos bw pos).le sum
  have eq : c • ((a*t/c) • v + (b*s/c) • w) = k • u := by
    rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pos.ne',mul_div_cancel₀ _ pos.ne',eu]
    change (a*t) • v + (b*s) • w = a • x.1 + b • y.1
    rw [← ev,← ew,smul_smul,smul_smul]
  obtain ⟨scale,dir⟩ := rim_scale_unique P pos (beltDomain_pos P (cut.1 hk))
    (hE line) (hE (ex.1 hu)) eq
  obtain ⟨vt,wt⟩ := ex.2 hv hw hu ⟨_,_,div_pos av pos,div_pos bw pos,sum,dir⟩
  have atD : (c,(a • x + b • y).2) ∈ D := by rw [scale]; exact hk
  obtain ⟨xd,yd⟩ := cut.2 ht hs atD ⟨a,b,ha,hb,one,rfl⟩
  exact ⟨⟨v,vt,t,xd,ev⟩,w,wt,s,yd,ew⟩

theorem belt_extreme (hE : E ⊆ rim P) (cv : Convex ℝ E) (ex : IsExtreme ℝ E T) :
    IsExtreme ℝ (beltBody P E) (beltBody P T) := by
  rw [beltBody_eq P T]
  exact beltSweep_extreme P hE cv ex IsExtreme.rfl

theorem belt_contact (hE : E ⊆ rim P) (hT : T ⊆ rim P) (cv : Convex ℝ E)
    (meet : IsExtreme ℝ E (E ∩ T)) :
    IsExtreme ℝ (beltBody P E) (beltBody P E ∩ beltBody P T) := by
  rw [belt_inter P hE hT]
  exact belt_extreme P hE cv meet

#print axioms rim_independent
#print axioms flat_extreme
#print axioms flip_extreme
#print axioms beltSweep
#print axioms beltBody_eq
#print axioms rim_scale_unique
#print axioms belt_inter
#print axioms beltSweep_extreme
#print axioms belt_extreme
#print axioms belt_contact
end
end PolyHex.Reflection
