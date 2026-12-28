import ToppPrimal

/-!
Punctured chart lemma for local increments. A bisecting plane gives two
star-convex punctured pieces. Their common punctured disk is connected
by bisecting again in a second coordinate, using the vertical axis.
-/
namespace PolyHex.Topp
open Set Filter Cubical Prescribed
open scoped Topology
variable {d : X → X → Bit} {S T : Set X} {c : X} {r : ℝ}

theorem RFlat.puncturedStar (h : RFlat d (S \ {c})) (cv : Convex ℝ S)
    {a} (st : StarConvex ℝ a (S \ {c})) : ExactOn d (S \ {c}) := by
  by_cases n : (S \ {c}).Nonempty
  · letI := st.contractibleSpace n
    obtain ⟨u,hu⟩ := h.integrate (by infer_instance)
    refine ⟨u,?_⟩
    intro x hx
    obtain ⟨U,op,m,f,hf⟩ := h x hx
    have co : IsOpen ({c}ᶜ : Set X) := isClosed_singleton.isOpen_compl
    obtain ⟨ρ,pos,small⟩ := Metric.isOpen_iff.mp (op.inter co) x ⟨m,hx.2⟩
    have b := Metric.mem_ball_self (x := x) pos
    have sub : Metric.ball x ρ ∩ S ⊆ S \ {c} := fun _ y => ⟨y.2,(small y.1).2⟩
    have s : Metric.ball x ρ ∩ S ⊆ U ∩ (S \ {c}) := fun _ y => ⟨(small y.1).1,sub y⟩
    have same := hu _ sub ((convex_ball x ρ).inter cv) f (hf.sub s) x ⟨b,hx.1⟩
    have ev := eventually_nhdsWithin_iff.mp (hf x ⟨m,hx⟩)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [Metric.ball_mem_nhds x pos,ev] with y b' ey hy
    exact (same y ⟨b',hy.1⟩).trans (ey ⟨(small b').1,hy⟩)
  · exact ⟨fun _ => 0,fun x hx => (n ⟨x,hx⟩).elim⟩

private def side (S : Set X) (c : X) (i : Fin 3) (b : Bool) :=
  S ∩ {p | if b then c i ≤ p i else p i ≤ c i}

private theorem side_convex (cv : Convex ℝ S) (c : X) (i : Fin 3) (b : Bool) :
    Convex ℝ (side S c i b) := by
  let L := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i
  cases b
  · exact cv.inter (convex_halfSpace_le L.isLinear _)
  · exact cv.inter (convex_halfSpace_ge L.isLinear _)

private theorem side_cover (S : Set X) (c : X) (i : Fin 3) :
    (side S c i true \ {c}) ∪ (side S c i false \ {c}) = S \ {c} := by
  ext x
  constructor
  · rintro (⟨⟨h,_⟩,n⟩|⟨⟨h,_⟩,n⟩) <;> exact ⟨h,n⟩
  · rintro ⟨h,n⟩
    rcases le_total (c i) (x i) with a|a
    · exact .inl ⟨⟨h,a⟩,n⟩
    · exact .inr ⟨⟨h,a⟩,n⟩

private theorem side_star (cv : Convex ℝ S) (i : Fin 3) (b : Bool)
    {p : X} (hp : p ∈ S) (off : if b then c i < p i else p i < c i) :
    StarConvex ℝ p (side S c i b \ {c}) := by
  have pm : p ∈ side S c i b := by
    refine ⟨hp,?_⟩
    cases b <;> exact le_of_lt off
  intro y hy s t hs ht st
  refine ⟨side_convex cv c i b pm hy.1 hs ht st,?_⟩
  rintro (e : s • p + t • y = c)
  rcases hs.eq_or_lt with zero|strict
  · have one : t = 1 := by linarith
    apply hy.2
    simpa only [← zero,one,zero_smul,one_smul,zero_add] using e
  have eq : s * p i + t * y i = c i := congrFun e i
  have mass := congrArg (fun a : ℝ => a * c i) st
  have other := hy.1.2
  cases b
  · have l := mul_lt_mul_of_pos_left (show p i < c i from off) strict
    have r := mul_le_mul_of_nonneg_left (show y i ≤ c i from other) ht
    dsimp only at mass
    linarith only [mass,eq,l,r]
  · have l := mul_lt_mul_of_pos_left (show c i < p i from off) strict
    have r := mul_le_mul_of_nonneg_left (show c i ≤ y i from other) ht
    dsimp only at mass
    linarith only [mass,eq,l,r]

private theorem axis_point (hc : c ∈ HalfSpace) (hr : 0 < r)
    (i : Fin 3) (b : Bool) (safe : i = 2 → b = true) :
    ∃ p ∈ Metric.ball c r ∩ HalfSpace,
      (if b then c i < p i else p i < c i) ∧ ∀ k ≠ i, p k = c k := by
  let y : X := fun k => if k = i then (if b then c i + 1 else c i - 1) else c k
  obtain ⟨p,hp,a,t,_,pos,eq,rfl⟩ := FacetGeometry.near_point
    Metric.isOpen_ball (Metric.mem_ball_self (x := c) hr) y
  have same (k : Fin 3) (ne : k ≠ i) : (a • c + t • y) k = c k := by
    change a * c k + t * y k = c k
    simp only [y,if_neg ne,← add_mul,eq,one_mul]
  have off : if b then c i < (a • c + t • y) i else (a • c + t • y) i < c i := by
    have e : (a+t) * c i = c i := by rw [eq,one_mul]
    cases b <;> simp [y] <;> linarith only [e,pos]
  refine ⟨_,⟨hp,?_⟩,off,same⟩
  change 0 ≤ (a • c + t • y) 2
  by_cases hi : i = 2
  · subst i
    rw [safe rfl] at off
    exact le_trans hc (le_of_lt off)
  rw [same 2 (Ne.symm hi)]
  exact hc

private theorem connected_star {a : X} (st : StarConvex ℝ a S) : IsPreconnected S := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  exact ⟨segment ℝ a x ∪ segment ℝ a y,
    union_subset (st.segment_subset hx) (st.segment_subset hy),
    Or.inl (right_mem_segment _ _ _), Or.inr (right_mem_segment _ _ _),
    IsPreconnected.union a (left_mem_segment _ _ _) (left_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected⟩

private theorem cross_section (hc : c ∈ HalfSpace) (hr : 0 < r) :
    let W := Metric.ball c r ∩ HalfSpace
    IsPreconnected ((side W c 0 true \ {c}) ∩ (side W c 0 false \ {c})) := by
  intro W
  let L := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have cv : Convex ℝ W := (convex_ball _ _).inter (convex_halfSpace_ge L.isLinear 0)
  let D := side W c 0 true ∩ side W c 0 false
  have ds : Convex ℝ D := (side_convex cv c 0 true).inter (side_convex cv c 0 false)
  have dm (x : X) (m : x ∈ W) (z : x 0 = c 0) : x ∈ D := ⟨⟨m,z.ge⟩,⟨m,z.le⟩⟩
  have e : (side W c 0 true \ {c}) ∩ (side W c 0 false \ {c}) = D \ {c} := by
    ext x
    exact ⟨fun a => ⟨⟨a.1.1,a.2.1⟩,a.1.2⟩,fun a => ⟨⟨a.1.1,a.2⟩,⟨a.1.2,a.2⟩⟩⟩
  have con (b : Bool) : IsPreconnected (side D c 1 b \ {c}) := by
    obtain ⟨p,hp,off,k⟩ := axis_point hc hr 1 b (fun bad => ((by decide : (1 : Fin 3) ≠ 2) bad).elim)
    exact connected_star (side_star ds 1 b (dm p hp (k 0 (by decide))) off)
  obtain ⟨z,hz,off,k⟩ := axis_point hc hr 2 true (fun _ => rfl)
  have zm := dm z hz (k 0 (by decide))
  have ne : z ∉ ({c} : Set X) := fun eq =>
    (show c 2 < z 2 from off).ne (congrFun (show z = c from eq).symm _)
  rw [e,← side_cover D c 1]
  exact IsPreconnected.union z ⟨⟨zm,(k 1 (by decide)).ge⟩,ne⟩
    ⟨⟨zm,(k 1 (by decide)).le⟩,ne⟩ (con true) (con false)

theorem RFlat.halfBall (hc : c ∈ HalfSpace) (hr : 0 < r)
    (h : RFlat d ((Metric.ball c r ∩ HalfSpace) \ {c})) :
    ExactOn d ((Metric.ball c r ∩ HalfSpace) \ {c}) := by
  let W := Metric.ball c r ∩ HalfSpace
  let L := LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2
  have cv : Convex ℝ W := (convex_ball _ _).inter (convex_halfSpace_ge L.isLinear 0)
  have part (b : Bool) : ExactOn d (side W c 0 b \ {c}) := by
    obtain ⟨p,hp,off,_⟩ := axis_point hc hr 0 b (fun bad => ((by decide : (0 : Fin 3) ≠ 2) bad).elim)
    exact (h.sub fun _ k => ⟨k.1.1,k.2⟩).puncturedStar (side_convex cv c 0 b)
      (side_star cv 0 b hp off)
  rw [← side_cover W c 0]
  apply (part true).join (part false) (cross_section hc hr)
  intro x hx
  rw [side_cover] at hx
  rcases lt_trichotomy (c 0) (x 0) with a|a|a
  · left
    refine ⟨⟨⟨hx.1,a.le⟩,hx.2⟩,?_⟩
    rw [side_cover]
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds a] with y l hy
    exact ⟨⟨hy.1,le_of_lt l⟩,hy.2⟩
  · exact .inr (.inr ⟨⟨⟨hx.1,a.le⟩,hx.2⟩,⟨⟨hx.1,a.ge⟩,hx.2⟩⟩)
  · right; left
    refine ⟨⟨⟨hx.1,a.le⟩,hx.2⟩,?_⟩
    rw [side_cover]
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [(isOpen_lt (continuous_apply 0) continuous_const).mem_nhds a] with y l hy
    exact ⟨⟨hy.1,le_of_lt l⟩,hy.2⟩

#print axioms RFlat.halfBall
end PolyHex.Topp
