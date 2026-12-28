import ToppHalf

/-!
Transfer from a punctured chart. No identification of the plane of a
half-space chart with the ambient boundary is needed.
-/
namespace PolyHex.Topp
open Set Filter Cubical Prescribed
open scoped Topology
variable {d : X → X → Bit} {S T : Set X} {p : X → X}

theorem RFlat.map (h : RFlat d S) (c : ContinuousOn p T) (m : MapsTo p T S) :
    RFlat (pull d p) T := by
  intro x hx
  obtain ⟨U,op,b,f,hf⟩ := h _ (m hx)
  have hit : p ⁻¹' U ∈ 𝓝[T] x := (c x hx) (op.mem_nhds b)
  obtain ⟨V,n,sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hit
  obtain ⟨W,small,wo,xw⟩ := mem_nhds_iff.mp n
  refine ⟨W,wo,xw,f ∘ p,hf.comp (c.mono inter_subset_right) ?_⟩
  exact fun _ k => ⟨sub ⟨small k.1,k.2⟩,m k.2⟩

theorem ExactOn.back (h : ExactOn (pull d p) T) {q : X → X}
    (c : ContinuousOn q S) (m : MapsTo q S T) (iv : ∀ x ∈ S, p (q x) = x) : ExactOn d S := by
  obtain ⟨f,hf⟩ := h
  refine ⟨f ∘ q,fun x hx => ?_⟩
  filter_upwards [hf.comp c m x hx,self_mem_nhdsWithin] with y hy ys
  simpa only [pull,iv _ hx,iv _ ys] using hy

theorem RFlat.chart {K W : Set X} (m : Manifold K) {x : X} (xk : x ∈ K)
    (ow : IsOpen W) (xw : x ∈ W) (fl : RFlat d ((W ∩ K) \ {x})) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ExactOn d ((U ∩ K) \ {x}) := by
  classical
  obtain ⟨U,V,uo,vo,xu,⟨e⟩⟩ := m x xk
  let a : ↥(U ∩ K) := ⟨x,xu,xk⟩
  let c := e a
  let f : X → X := fun y => if h : y ∈ V ∩ HalfSpace then (e.symm ⟨y,h⟩).val else 0
  let g : X → X := fun y => if h : y ∈ U ∩ K then (e ⟨y,h⟩).val else 0
  have cf : ContinuousOn f (V ∩ HalfSpace) := by
    rw [continuousOn_iff_continuous_restrict]
    have eq : (V ∩ HalfSpace).restrict f = fun y => (e.symm y).val := by
      funext y
      exact dif_pos y.property
    rw [eq]
    exact continuous_subtype_val.comp e.symm.continuous
  have cg : ContinuousOn g (U ∩ K) := by
    rw [continuousOn_iff_continuous_restrict]
    have eq : (U ∩ K).restrict g = fun y => (e y).val := by
      funext y
      exact dif_pos y.property
    rw [eq]
    exact continuous_subtype_val.comp e.continuous
  have fg (y : X) (hy : y ∈ U ∩ K) : f (g y) = y := by
    unfold g f
    rw [dif_pos hy,dif_pos (e ⟨y,hy⟩).property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨y,hy⟩)
  have gx : g x = c.val := dif_pos a.property
  have fc : f c.val = x := gx ▸ fg x a.property
  have e1 : f ⁻¹' W ∈ 𝓝[V ∩ HalfSpace] c.val := (cf _ c.property)
    (ow.mem_nhds (show f c.val ∈ W by rw [fc]; exact xw))
  obtain ⟨W₁,n1,s1⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e1
  obtain ⟨r,pos,small⟩ := Metric.mem_nhds_iff.mp (inter_mem n1 (vo.mem_nhds c.property.1))
  let D := (Metric.ball c.val r ∩ HalfSpace) \ {c.val}
  have sub : D ⊆ V ∩ HalfSpace := fun _ h => ⟨(small h.1.1).2,h.1.2⟩
  have into : MapsTo f D ((W ∩ K) \ {x}) := by
    intro y hy
    have yv := sub hy
    refine ⟨⟨s1 ⟨(small hy.1.1).1,yv⟩,?_⟩,?_⟩
    · unfold f
      rw [dif_pos yv]
      exact (e.symm ⟨y,yv⟩).property.2
    · rintro (eq : f y = x)
      unfold f at eq
      rw [dif_pos yv] at eq
      have e' : e.symm ⟨y,yv⟩ = a := Subtype.ext eq
      have v := congrArg e e'
      rw [e.apply_symm_apply] at v
      exact hy.2 (congrArg Subtype.val v)
  have ex := RFlat.halfBall c.property.2 pos (fl.map (cf.mono sub) into)
  have b : Metric.ball c.val r ∈ 𝓝 (g x) := by rw [gx]; exact Metric.ball_mem_nhds _ pos
  have e2 : g ⁻¹' Metric.ball c.val r ∈ 𝓝[U ∩ K] x := (cg _ a.property) b
  obtain ⟨W₂,n2,s2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp e2
  obtain ⟨R,s,ro,xr⟩ := mem_nhds_iff.mp (inter_mem n2 (uo.mem_nhds xu))
  have rs : (R ∩ K) \ {x} ⊆ U ∩ K := fun _ h => ⟨(s h.1.1).2,h.1.2⟩
  refine ⟨R,ro,xr,ex.back (cg.mono rs) ?_ (fun y hy => fg y (rs hy))⟩
  intro y hy
  have yy := rs hy
  refine ⟨⟨s2 ⟨(s hy.1.1).1,yy⟩,?_⟩,?_⟩
  · unfold g
    rw [dif_pos yy]
    exact (e ⟨y,yy⟩).property.2
  · rintro (eq : g y = c.val)
    exact hy.2 ((fg _ yy).symm.trans ((congrArg f eq).trans fc))

#print axioms RFlat.chart
end PolyHex.Topp
