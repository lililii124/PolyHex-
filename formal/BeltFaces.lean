import BeltLayers

/-!
# The belt side of a layer contact

The two upper edges of the profile have exactly the parameter
intervals and heights of the two layer sweeps on the rim. Exposing
such an edge and restricting the rim to an extreme subset therefore
gives an extreme subset of the full belt cell. The lower edges follow
by reflection.
-/
namespace PolyHex.Reflection
open Set
variable {ι : Type*} (P : Supports ι)

def beltSide (f : Fin 4) : Set (ℝ × ℝ) :=
  {z | z ∈ beltDomain P ∧ beltCut P f z = beltRhs P f}

theorem beltSide_extreme (f : Fin 4) : IsExtreme ℝ (beltDomain P) (beltSide P f) := by
  refine ⟨fun _ h => h.1,?_⟩
  rintro x hx y hy z ⟨_,hz⟩ ⟨a,b,ha,hb,one,rfl⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hz
  have eq : a * beltRhs P f + b * beltRhs P f = beltRhs P f := by
    rw [← add_mul,one,one_mul]
  have ax := mul_le_mul_of_nonneg_left (hx f) ha.le
  have by' := mul_le_mul_of_nonneg_left (hy f) hb.le
  exact ⟨⟨hx,mul_left_cancel₀ ha.ne' (le_antisymm (by linarith only [hz,eq,by']) ax)⟩,
    ⟨hy,mul_left_cancel₀ hb.ne' (le_antisymm (by linarith only [hz,eq,ax]) by')⟩⟩

private theorem belt_rows (t y : ℝ) :
    (t,y) ∈ beltDomain P ↔ -P.η ≤ y-P.η*t ∧ P.η ≤ 3*(P.η*t)-y ∧
      -P.η ≤ -(P.η*t)-y ∧ P.η ≤ 3*(P.η*t)+y := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨a,b,c,d⟩ f
    fin_cases f
    · exact a
    · exact b
    · exact c
    · exact d

theorem beltSide_outer (t y : ℝ) :
    (t,y) ∈ beltSide P 2 ↔ t ∈ Icc (1/2:ℝ) 1 ∧ P.η + t * (0-P.η) = y := by
  change ((t,y) ∈ beltDomain P ∧ -(P.η*t)-y = -P.η) ↔ _
  rw [belt_rows]
  constructor
  · rintro ⟨⟨a,b,_,_⟩,eq⟩
    exact ⟨⟨(mul_le_mul_left P.pos).mp (by linarith only [b,eq]),
      (mul_le_mul_left P.pos).mp (by linarith only [a,eq])⟩,by linarith only [eq]⟩
  · rintro ⟨⟨lo,hi⟩,eq⟩
    have a := mul_le_mul_of_nonneg_left lo P.pos.le
    have b := mul_le_mul_of_nonneg_left hi P.pos.le
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> linarith only [P.pos,a,b,eq]

theorem beltSide_inner (t y : ℝ) :
    (t,y) ∈ beltSide P 1 ↔ t ∈ Icc (1/3:ℝ) (1/2) ∧ -P.η + t * (0- -3*P.η) = y := by
  change ((t,y) ∈ beltDomain P ∧ 3*(P.η*t)-y = P.η) ↔ _
  rw [belt_rows]
  constructor
  · rintro ⟨⟨_,_,c,d⟩,eq⟩
    exact ⟨⟨(mul_le_mul_left P.pos).mp (by linarith only [d,eq]),
      (mul_le_mul_left P.pos).mp (by linarith only [c,eq])⟩,by linarith only [eq]⟩
  · rintro ⟨⟨lo,hi⟩,eq⟩
    have a := mul_le_mul_of_nonneg_left lo P.pos.le
    have b := mul_le_mul_of_nonneg_left hi P.pos.le
    refine ⟨⟨?_,?_,?_,?_⟩,?_⟩ <;> linarith only [P.pos,a,b,eq]

theorem layerA_liftRim (E : Set Plane) :
    layerA P (liftRim E) = beltSweep E (beltSide P 2) := by
  ext z
  constructor
  · rintro ⟨⟨v,y⟩,⟨hv,hy⟩,t,ht,eq⟩
    change y = 0 at hy
    subst y
    exact ⟨v,hv,t,(beltSide_outer P t z.2).mpr ⟨ht,congrArg Prod.snd eq⟩,congrArg Prod.fst eq⟩
  · rintro ⟨v,hv,t,ht,eq⟩
    obtain ⟨bounds,height⟩ := (beltSide_outer P t z.2).mp ht
    exact ⟨(v,0),⟨hv,rfl⟩,t,bounds,Prod.ext eq height⟩

theorem layerB_liftRim (E : Set Plane) :
    layerB P (liftRim E) = beltSweep E (beltSide P 1) := by
  have first (v : Plane) : k₀ P (v,0) = 1/3 := by
    change P.η / (3*P.η+0) = 1/3
    field_simp [P.pos.ne']
    exact mul_comm _ _
  ext z
  constructor
  · rintro ⟨⟨v,y⟩,⟨hv,hy⟩,t,ht,eq⟩
    change y = 0 at hy
    subst y
    change t ∈ Icc (k₀ P (v,0)) (1/2) at ht
    rw [first] at ht
    exact ⟨v,hv,t,(beltSide_inner P t z.2).mpr ⟨ht,congrArg Prod.snd eq⟩,congrArg Prod.fst eq⟩
  · rintro ⟨v,hv,t,ht,eq⟩
    obtain ⟨bounds,height⟩ := (beltSide_inner P t z.2).mp ht
    refine ⟨(v,0),⟨hv,rfl⟩,t,?_,Prod.ext eq height⟩
    change t ∈ Icc (k₀ P (v,0)) (1/2)
    rwa [first]

variable {G : Set Point} {E : Set Plane}

theorem liftRim_extreme (ex : IsExtreme ℝ (liftRim E) (G ∩ liftRim E)) :
    ∃ T, IsExtreme ℝ E T ∧ G ∩ liftRim E = liftRim T := by
  let T : Set Plane := {x | (x,0) ∈ G ∩ liftRim E}
  refine ⟨T,⟨fun _ h => h.2.1,?_⟩,?_⟩
  · rintro x hx y hy z hz ⟨a,b,ha,hb,one,rfl⟩
    have line : (a • x + b • y,(0:ℝ)) ∈ openSegment ℝ ((x,0) : Point) (y,0) := by
      refine ⟨a,b,ha,hb,one,Prod.ext rfl ?_⟩
      change a*0 + b*0 = 0
      rw [mul_zero,mul_zero,zero_add]
    exact ex.2 ⟨hx,rfl⟩ ⟨hy,rfl⟩ hz line
  · ext ⟨x,y⟩
    change ((x,y) ∈ G ∧ x ∈ E ∧ y = 0) ↔ ((x,0) ∈ G ∧ x ∈ E ∧ (0:ℝ) = 0) ∧ y = 0
    constructor
    · rintro ⟨a,b,rfl⟩
      exact ⟨⟨a,b,rfl⟩,rfl⟩
    · rintro ⟨⟨a,b,_⟩,rfl⟩
      exact ⟨a,b,rfl⟩

theorem belt_mirror_extreme (ex : IsExtreme ℝ (beltBody P E) (beltBody P E ∩ G)) :
    IsExtreme ℝ (beltBody P E) (beltBody P E ∩ mirror '' G) := by
  have tr := flip_extreme ex
  rw [image_inter (show Function.Injective mirror from flip.injective),mirror_belt] at tr
  exact tr

variable [Fintype ι] [Nonempty ι]

theorem belt_layerA_extreme (hG : G ⊆ surface P) (hE : E ⊆ rim P) (cv : Convex ℝ E)
    (ex : IsExtreme ℝ (liftRim E) (G ∩ liftRim E)) :
    IsExtreme ℝ (beltBody P E) (beltBody P E ∩ layerA P G) := by
  obtain ⟨T,e,eq⟩ := liftRim_extreme ex
  rw [inter_comm,layerA_belt P hG hE,eq,layerA_liftRim]
  exact beltSweep_extreme P hE cv e (beltSide_extreme P 2)

theorem belt_layerB_extreme (hb : HeightBound P) (hG : G ⊆ surface P) (hE : E ⊆ rim P)
    (cv : Convex ℝ E) (ex : IsExtreme ℝ (liftRim E) (G ∩ liftRim E)) :
    IsExtreme ℝ (beltBody P E) (beltBody P E ∩ layerB P G) := by
  obtain ⟨T,e,eq⟩ := liftRim_extreme ex
  rw [inter_comm,layerB_belt P hb hG hE,eq,layerB_liftRim]
  exact beltSweep_extreme P hE cv e (beltSide_extreme P 1)

theorem belt_mirror_layerA_extreme (hG : G ⊆ surface P) (hE : E ⊆ rim P) (cv : Convex ℝ E)
    (ex : IsExtreme ℝ (liftRim E) (G ∩ liftRim E)) :
    IsExtreme ℝ (beltBody P E) (beltBody P E ∩ mirror '' layerA P G) :=
  belt_mirror_extreme P (belt_layerA_extreme P hG hE cv ex)

theorem belt_mirror_layerB_extreme (hb : HeightBound P) (hG : G ⊆ surface P)
    (hE : E ⊆ rim P) (cv : Convex ℝ E) (ex : IsExtreme ℝ (liftRim E) (G ∩ liftRim E)) :
    IsExtreme ℝ (beltBody P E) (beltBody P E ∩ mirror '' layerB P G) :=
  belt_mirror_extreme P (belt_layerB_extreme P hb hG hE cv ex)

#print axioms beltSide
#print axioms beltSide_extreme
#print axioms beltSide_outer
#print axioms beltSide_inner
#print axioms layerA_liftRim
#print axioms layerB_liftRim
#print axioms liftRim_extreme
#print axioms belt_mirror_extreme
#print axioms belt_layerA_extreme
#print axioms belt_layerB_extreme
#print axioms belt_mirror_layerA_extreme
#print axioms belt_mirror_layerB_extreme
end PolyHex.Reflection
