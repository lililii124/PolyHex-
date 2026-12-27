import TheoremOne
import ExactSkin
import HalfFacets
import Mathlib.Analysis.Convex.Join

/-! Splitting all prescribed quadrilaterals along arbitrary diagonals. -/

namespace PolyHex.Prescribed
open Cubical Set

variable {K : Set X} {F q : ℕ}

private def start (d : Bool) : Fin 4 := if d then 1 else 0
private def stop (d : Bool) := start d + 2
private def tip (d b : Bool) := if b then start d + 3 else start d + 1

def baseDiagonal (g : Quad) (d : Bool) : Set X := segment ℝ (g.v (start d)) (g.v (stop d))

private theorem indices : ∀ (d b : Bool) (i : Fin 4),
    i = start d ∨ i = stop d ∨ i = tip d b ∨ i = tip d (!b) := by decide

private theorem crossing (g : Quad) (d b : Bool) :
    ∃ z, z ∈ openSegment ℝ (g.v (start d)) (g.v (stop d)) ∧
      z ∈ openSegment ℝ (g.v (tip d b)) (g.v (tip d (!b))) := by
  obtain ⟨z,p,q⟩ := g.diagonals
  cases d <;> cases b
  · exact ⟨z,p,q⟩
  · exact ⟨z,p,by rw [openSegment_symm]; exact q⟩
  · exact ⟨z,q,by rw [openSegment_symm]; exact p⟩
  · exact ⟨z,q,p⟩

private theorem join_body (g : Quad) (d b : Bool) :
    g.body = convexJoin ℝ (baseDiagonal g d)
      (segment ℝ (g.v (tip d b)) (g.v (tip d (!b)))) := by
  unfold Quad.body baseDiagonal
  rw [convexJoin_segments]
  congr 1
  apply Subset.antisymm
  · rintro _ ⟨i,rfl⟩
    rcases indices d b i with rfl|rfl|rfl|rfl <;> simp
  · simp [insert_subset_iff]

private theorem join_half (g : Quad) (d b : Bool) :
    halfQuad g d b = convexJoin ℝ (baseDiagonal g d) {g.v (tip d b)} := by
  unfold baseDiagonal
  rw [convexJoin_segment_singleton]
  change convexHull ℝ ({g.v (start d),g.v (tip d b),g.v (stop d)} : Set X) = _
  rw [Set.pair_comm (g.v (tip d b)) (g.v (stop d))]

theorem halfQuad_convex (g : Quad) (d b : Bool) : Convex ℝ (halfQuad g d b) :=
  convex_convexHull ℝ _

theorem halfQuad_subset (g : Quad) (d b : Bool) : halfQuad g d b ⊆ g.body := by
  apply convexHull_mono
  simp [insert_subset_iff]

private theorem diagonal_subset (g : Quad) (d b : Bool) :
    baseDiagonal g d ⊆ halfQuad g d b := by
  rw [join_half]
  exact subset_convexJoin_left (singleton_nonempty _)

private theorem tip_mem (g : Quad) (d b : Bool) : g.v (tip d b) ∈ halfQuad g d b :=
  subset_convexHull ℝ _ (by
    change g.v (tip d b) ∈ ({g.v (start d),g.v (tip d b),g.v (stop d)} : Set X)
    simp)

private theorem split_segment {x y z : X} (hz : z ∈ segment ℝ x y) :
    segment ℝ x y ⊆ segment ℝ x z ∪ segment ℝ y z := by
  rw [segment_eq_image_lineMap] at hz
  obtain ⟨t,_,ht⟩ := hz
  have cut := openSegment_subset_union (𝕜 := ℝ) x y (z := z) ⟨t,ht⟩
  intro p hp
  rw [← insert_endpoints_openSegment] at hp
  rcases hp with rfl|rfl|hp
  · exact Or.inl (left_mem_segment _ _ _)
  · exact Or.inr (left_mem_segment _ _ _)
  rcases cut hp with rfl|h|h
  · exact Or.inl (right_mem_segment _ _ _)
  · exact Or.inl (openSegment_subset_segment _ _ _ h)
  · exact Or.inr (by rw [segment_symm]; exact openSegment_subset_segment _ _ _ h)

/-- Split the second diagonal at its intersection with the first. Every
    point of the hull lies on a segment joining the two diagonals. -/
theorem halfQuad_union (g : Quad) (d : Bool) :
    halfQuad g d false ∪ halfQuad g d true = g.body := by
  refine Subset.antisymm (union_subset (halfQuad_subset _ _ _) (halfQuad_subset _ _ _)) ?_
  obtain ⟨z,hz,hz'⟩ := crossing g d false
  have hzD : z ∈ baseDiagonal g d := openSegment_subset_segment ℝ _ _ hz
  have inner (b : Bool) : segment ℝ (g.v (tip d b)) z ⊆ halfQuad g d b :=
    (halfQuad_convex _ _ _).segment_subset (tip_mem _ _ _) (diagonal_subset _ _ _ hzD)
  intro p hp
  rw [join_body g d false] at hp
  obtain ⟨x,hx,y,hy,h⟩ := mem_convexJoin.mp hp
  rcases split_segment (openSegment_subset_segment ℝ _ _ hz') hy with h₀|h₁
  · exact Or.inl ((halfQuad_convex _ _ false).segment_subset
      (diagonal_subset _ _ _ hx) (inner false h₀) h)
  · exact Or.inr ((halfQuad_convex _ _ true).segment_subset
      (diagonal_subset _ _ _ hx) (inner true h₁) h)


/- A real affine coordinate vanishes on the chosen diagonal and takes
   opposite strict signs at the other two corners. -/

private structure Score (g : Quad) (d b : Bool) where
  val : X → ℝ
  map : ∀ x y : X, ∀ s t : ℝ, s+t = 1 →
    val (s • x + t • y) = s * val x + t * val y
  first : val (g.v (start d)) = 0
  last : val (g.v (stop d)) = 0
  pos : 0 < val (g.v (tip d b))
  neg : val (g.v (tip d (!b))) < 0

private def minor (a c : X) (i j : Fin 3) (x : X) :=
  (c i-a i)*(x j-a j) - (c j-a j)*(x i-a i)

private theorem nonzero_minor {a c p : X} (ne : c ≠ a)
    (ind : AffineIndependent ℝ ![p,a,c]) :
    ∃ i j, minor a c i j p ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  by_contra! zero
  apply affineIndependent_iff_not_collinear_set.mp ind
  apply collinear_insert_of_mem_affineSpan_pair
  let r := (p i - a i) / (c i - a i)
  have eq : AffineMap.lineMap a c r = p := by
    rw [AffineMap.lineMap_apply_module']
    funext j
    have det := zero i j
    unfold minor at det
    change r * (c j-a j) + a j = p j
    unfold r
    field_simp [sub_ne_zero.mpr hi]
    linarith only [det]
  rw [← eq]
  apply AffineMap.lineMap_mem
  · exact subset_affineSpan ℝ _ (by simp)
  · exact subset_affineSpan ℝ _ (by simp)

private theorem score_exists (g : Quad) (d b : Bool) : Nonempty (Score g d b) := by
  have distinct : tip d b ≠ start d ∧ start d ≠ stop d ∧ stop d ≠ tip d b := by
    cases d <;> cases b <;> decide
  have ind := g.three _ _ _ distinct.1 distinct.2.1 distinct.2.2
  obtain ⟨i,j,h⟩ := nonzero_minor (fun eq => distinct.2.1 (g.inj eq.symm)) ind
  let det := minor (g.v (start d)) (g.v (stop d)) i j
  let u := fun x => det x / det (g.v (tip d b))
  have one : u (g.v (tip d b)) = 1 := div_self h
  have first : u (g.v (start d)) = 0 := by simp [u,det,minor]
  have last : u (g.v (stop d)) = 0 := by
    unfold u det minor
    rw [mul_comm, sub_self, zero_div]
  have lin (x y : X) (s t : ℝ) (sum : s+t = 1) :
      u (s • x + t • y) = s * u x + t * u y := by
    have hs : s = 1-t := by linarith
    rw [hs]
    simp only [u,det,minor,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  refine ⟨⟨u,lin,first,last,one.symm ▸ zero_lt_one,?_⟩⟩
  obtain ⟨z,⟨r,t,_,_,rt,diag⟩,⟨v,w,hv,hw,vw,other⟩⟩ := crossing g d b
  have hz : u z = 0 := by rw [← diag,lin _ _ _ _ rt, first,last]; ring
  rw [← other,lin _ _ _ _ vw,one] at hz
  by_contra! nonneg
  linarith only [hv,hz,mul_nonneg hw.le nonneg]

namespace Score

variable {g : Quad} {d b : Bool} (u : Score g d b)

private theorem on_diagonal {x : X} (hx : x ∈ baseDiagonal g d) : u.val x = 0 := by
  obtain ⟨s,t,_,_,sum,rfl⟩ := hx
  rw [u.map _ _ _ _ sum,u.first,u.last]
  ring

private theorem layer (c : Bool) {x : X} (hx : x ∈ halfQuad g d c) :
    ∃ t : ℝ, 0 ≤ t ∧ u.val x = t * u.val (g.v (tip d c)) ∧
      (t = 0 → x ∈ baseDiagonal g d) := by
  rw [join_half] at hx
  obtain ⟨y,hy,z,hz,s,t,_,ht,sum,rfl⟩ := mem_convexJoin.mp hx
  have eq : z = g.v (tip d c) := hz
  subst z
  refine ⟨t,ht,?_,?_⟩
  · rw [u.map _ _ _ _ sum, u.on_diagonal hy, mul_zero, zero_add]
  · intro h
    rw [h,add_zero] at sum
    rw [h,sum,one_smul,zero_smul,add_zero]
    exact hy

private theorem on_half {x : X} (hx : x ∈ halfQuad g d b) :
    0 ≤ u.val x ∧ (u.val x = 0 → x ∈ baseDiagonal g d) := by
  obtain ⟨t,ht,eq,zero⟩ := u.layer b hx
  rw [eq]
  exact ⟨mul_nonneg ht u.pos.le,fun e => zero ((mul_eq_zero.mp e).resolve_right u.pos.ne')⟩

private theorem off_half {x : X} (hx : x ∈ halfQuad g d (!b)) :
    u.val x ≤ 0 ∧ (u.val x = 0 → x ∈ baseDiagonal g d) := by
  obtain ⟨t,ht,eq,zero⟩ := u.layer (!b) hx
  rw [eq]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos ht u.neg.le,
    fun e => zero ((mul_eq_zero.mp e).resolve_right u.neg.ne)⟩

private theorem classify {x : X} (hx : x ∈ g.body) :
    (x ∈ halfQuad g d b ↔ 0 ≤ u.val x) ∧ (u.val x = 0 → x ∈ baseDiagonal g d) := by
  have either : x ∈ halfQuad g d b ∨ x ∈ halfQuad g d (!b) := by
    rw [← halfQuad_union g d] at hx
    cases b
    · exact hx
    · exact Or.symm hx
  rcases either with inH|out
  · exact ⟨⟨fun _ => (u.on_half inH).1, fun _ => inH⟩,(u.on_half inH).2⟩
  · obtain ⟨le,zero⟩ := u.off_half out
    exact ⟨⟨fun p => (u.on_half p).1,
      fun ge => diagonal_subset _ _ _ (zero (le_antisymm le ge))⟩,zero⟩

end Score

theorem halfQuad_inter (g : Quad) (d b : Bool) :
    halfQuad g d b ∩ halfQuad g d (!b) = baseDiagonal g d := by
  obtain ⟨u⟩ := score_exists g d b
  apply Subset.antisymm
  · rintro p ⟨hp,hp'⟩
    exact (u.on_half hp).2 (le_antisymm (u.off_half hp').1 (u.on_half hp).1)
  · exact subset_inter (diagonal_subset _ _ _) (diagonal_subset _ _ _)

theorem halfQuad_ne (g : Quad) (d : Bool) : halfQuad g d false ≠ halfQuad g d true := by
  obtain ⟨u⟩ := score_exists g d false
  intro eq
  have hp := tip_mem g d false
  rw [eq] at hp
  exact not_le_of_gt u.pos (u.off_half hp).1

theorem halfQuad_contact (g : Quad) (d b c : Bool) :
    IsExtreme ℝ (halfQuad g d b) (halfQuad g d b ∩ halfQuad g d c) := by
  by_cases eq : b = c
  · rw [eq,inter_self]
  have other : c = !b := by cases b <;> cases c <;> simp_all
  rw [other, halfQuad_inter]
  obtain ⟨u⟩ := score_exists g d b
  refine ⟨diagonal_subset _ _ _, ?_⟩
  intro x hx y hy z hz hs
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := hs
  have zero := u.on_diagonal hz
  rw [u.map _ _ _ _ sum] at zero
  obtain ⟨px,ex⟩ := u.on_half hx
  obtain ⟨py,ey⟩ := u.on_half hy
  obtain ⟨zx,zy⟩ := (add_eq_zero_iff_of_nonneg (mul_nonneg hs.le px)
    (mul_nonneg ht.le py)).mp zero
  exact ⟨ex ((mul_eq_zero.mp zx).resolve_left hs.ne'),
    ey ((mul_eq_zero.mp zy).resolve_left ht.ne')⟩

private theorem Score.cross {g : Quad} {d b : Bool} (u : Score g d b)
    {x y : X} (neg : u.val x < 0) (pos : 0 < u.val y) :
    ∃ p ∈ openSegment ℝ x y, u.val p = 0 := by
  have gap : 0 < u.val y - u.val x := sub_pos.mpr (neg.trans pos)
  let s := u.val y / (u.val y - u.val x)
  let t := -u.val x / (u.val y - u.val x)
  have sum : s+t = 1 := by
    unfold s t
    rw [← add_div, ← sub_eq_add_neg,div_self gap.ne']
  refine ⟨_, ⟨s,t, div_pos pos gap, div_pos (neg_pos.mpr neg) gap, sum, rfl⟩, ?_⟩
  rw [u.map _ _ _ _ sum]
  unfold s t
  ring

namespace Grid

variable (Q : Grid K F q) {f g : Fin F}

/-- A common face containing an entire diagonal contains the crossing,
    so the two quadrilaterals coincide. -/
private theorem diagonal_owner {d : Bool}
    (inside : baseDiagonal (Q.quad g) d ⊆ (Q.quad f).body) : g = f := by
  obtain ⟨z,u,v⟩ := (Q.quad g).diagonals
  have hz : z ∈ baseDiagonal (Q.quad g) d := by
    cases d
    · exact openSegment_subset_segment ℝ _ _ u
    · exact openSegment_subset_segment ℝ _ _ v
  have origin := halfQuad_subset _ _ false (diagonal_subset _ _ _ hz)
  have all := (Q.quad g).center_forces (Q.meet g f)
    ((Q.quad g).convex.inter (Q.quad f).convex) ⟨origin,inside hz⟩ u v
  have sub : (Q.quad g).body ⊆ (Q.quad f).body := fun x hx => (all hx).2
  have rev := Q.meet f g
  rw [inter_eq_self_of_subset_right sub] at rev
  exact Q.unique (Quad.rigid rev)

/-- A different parent can touch a diagonal only at an extreme endpoint. -/
private theorem diagonal_corner (ne : f ≠ g) {d : Bool} {z : X}
    (hf : z ∈ (Q.quad f).body) (hd : z ∈ baseDiagonal (Q.quad g) d) :
    z ∈ (Q.quad g).body.extremePoints ℝ := by
  unfold baseDiagonal at hd
  rw [← insert_endpoints_openSegment] at hd
  rcases hd with rfl|rfl|h
  · exact (Q.quad g).corners _
  · exact (Q.quad g).corners _
  have ha := ((Q.quad g).corners (start d)).1
  have hc := ((Q.quad g).corners (stop d)).1
  have hz := (Q.quad g).convex.openSegment_subset ha hc h
  obtain ⟨a,c⟩ := (Q.meet g f).2 ha hc ⟨hz,hf⟩ h
  exact (ne.symm (Q.diagonal_owner (d := d) ((Q.quad f).convex.segment_subset a.2 c.2))).elim

/-- A common parent face cannot straddle the diagonal. Otherwise the
    crossing of a segment would be an extreme endpoint of the parent. -/
private theorem stays_in_half (ne : f ≠ g) {d b : Bool} (u : Score (Q.quad g) d b)
    {x y z : X} (hx : x ∈ (Q.quad f).body ∩ (Q.quad g).body)
    (hy : y ∈ (Q.quad f).body ∩ (Q.quad g).body)
    (hz : z ∈ halfQuad (Q.quad g) d b) (hs : z ∈ openSegment ℝ x y) :
    x ∈ halfQuad (Q.quad g) d b := by
  apply (u.classify hx.2).1.mpr
  by_contra! neg
  have pos : 0 < u.val y := by
    by_contra! np
    obtain ⟨s,t,hs,ht,sum,rfl⟩ := hs
    have ge := (u.on_half hz).1
    rw [u.map _ _ _ _ sum] at ge
    exact (not_lt_of_ge ge) (add_neg_of_neg_of_nonpos
      (mul_neg_of_pos_of_neg hs neg) (mul_nonpos_of_nonneg_of_nonpos ht.le np))
  obtain ⟨p,hp,eq⟩ := u.cross neg pos
  have pm := ((Q.quad f).convex.inter (Q.quad g).convex).openSegment_subset hx hy hp
  have extreme := Q.diagonal_corner ne pm.1 ((u.classify pm.2).2 eq)
  have same := (extreme.2 hx.2 hy.2 hp).1
  exact neg.ne ((congrArg u.val same).trans eq)

/-- Either diagonal can be prescribed independently for each parent face. -/
def triangle (diag : Fin F → Bool) (i : Fin F × Bool) : Set X :=
  halfQuad (Q.quad i.1) (diag i.1) i.2

theorem triangle_contact (diag : Fin F → Bool) (i j : Fin F × Bool) :
    IsExtreme ℝ (Q.triangle diag i) (Q.triangle diag i ∩ Q.triangle diag j) := by
  obtain ⟨f,a⟩ := i
  obtain ⟨g,b⟩ := j
  by_cases eq : f = g
  · subst g
    exact halfQuad_contact (Q.quad f) (diag f) a b
  obtain ⟨u⟩ := score_exists (Q.quad g) (diag g) b
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy z hz hs
  have sub₁ := halfQuad_subset (Q.quad f) (diag f) a
  have sub₂ := halfQuad_subset (Q.quad g) (diag g) b
  obtain ⟨xm,ym⟩ := (Q.meet f g).2 (sub₁ hx) (sub₁ hy) ⟨sub₁ hz.1, sub₂ hz.2⟩ hs
  exact ⟨⟨hx,Q.stays_in_half eq u xm ym hz.2 hs⟩,
    ⟨hy,Q.stays_in_half eq u ym xm hz.2 (by rw [openSegment_symm]; exact hs)⟩⟩

theorem triangle_injective (diag : Fin F → Bool) : Function.Injective (Q.triangle diag) := by
  rintro ⟨f,a⟩ ⟨g,b⟩ eq
  change halfQuad (Q.quad f) (diag f) a = halfQuad (Q.quad g) (diag g) b at eq
  have sub := halfQuad_subset (Q.quad g) (diag g) b
  rw [← eq] at sub
  have same := Q.diagonal_owner ((diagonal_subset (Q.quad f) (diag f) a).trans sub)
  subst g
  cases a <;> cases b
  · rfl
  · exact (halfQuad_ne _ _ eq).elim
  · exact (halfQuad_ne _ _ eq.symm).elim
  · rfl

theorem triangle_skin (diag : Fin F → Bool) (x : X) :
    x ∈ frontier K ↔ ∃ i, x ∈ Q.triangle diag i := by
  rw [Q.skin]
  constructor
  · rintro ⟨f,h⟩
    rw [← halfQuad_union (Q.quad f) (diag f)] at h
    rcases h with h|h
    · exact ⟨⟨f,false⟩,h⟩
    · exact ⟨⟨f,true⟩,h⟩
  · rintro ⟨⟨f,b⟩,h⟩
    exact ⟨f,halfQuad_subset (Q.quad f) (diag f) b h⟩

end Grid

#print axioms halfQuad_union
#print axioms halfQuad_convex
#print axioms halfQuad_subset
#print axioms halfQuad_inter
#print axioms halfQuad_ne
#print axioms halfQuad_contact
#print axioms Grid.triangle_contact
#print axioms Grid.triangle_injective
#print axioms Grid.triangle_skin

end PolyHex.Prescribed
