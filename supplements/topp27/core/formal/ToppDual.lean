import ToppChart

/-!
Facet jumps with locally exact and unique potentials off finitely many
vertices admit a global primitive on a simply connected manifold.
-/
namespace PolyHex.Topp
open Set Filter Cubical Prescribed
open scoped Topology
variable {K V : Set X} {ι : Type} [Finite ι] {C : ι → Set X}
    {a : ι → ι → Prop} {j : ι → ι → Bit}

private theorem punctured_convex {S : Set X} (cv : Convex ℝ S)
    (full : (interior S).Nonempty) (c : X) : IsPreconnected (S \ {c}) := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let L := fun b : X => (affineSpan ℝ ({b,c} : Set X) : Set X)
  have thin (b : X) : Thin (L b) :=
    Thin.of_collinear (collinear_of_span (collinear_pair ℝ b c) (Subset.refl _))
  obtain ⟨z,hz,zw⟩ :=
    (Thin.dense ((thin x).union (thin y))).exists_mem_open isOpen_interior full
  have leg (b : X) (hb : b ∈ S \ {c}) (avoid : z ∉ L b) : segment ℝ b z ⊆ S \ {c} := by
    intro p hp
    refine ⟨cv.segment_subset hb.1 (interior_subset zw) hp,?_⟩
    rintro (rfl : p = c)
    have h := (mem_segment_iff_wbtw.mp hp).collinear
    exact avoid (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) hb.2)
  exact ⟨segment ℝ x z ∪ segment ℝ y z,
    union_subset (leg x hx (fun h => hz (Or.inl h))) (leg y hy (fun h => hz (Or.inr h))),
    Or.inl (left_mem_segment _ _ _),Or.inr (left_mem_segment _ _ _),
    IsPreconnected.union z (right_mem_segment _ _ _) (right_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected⟩

private theorem isolated (fin : V.Finite) (x : X) :
    ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ y ∈ W, y ≠ x → y ∉ V :=
  ⟨(V \ {x})ᶜ,(fin.diff _).isClosed.isOpen_compl,fun k => k.2 rfl,
    fun _ k ne h => k ⟨h,ne⟩⟩

omit [Finite ι] in
theorem InStar.down {x y : X} {f : ι → Bit} (h : InStar C a j x f)
    (near : y ∈ nearCells C x) : InStar C a j y f :=
  fun i k b m n => h i k b (near i m) (near k n)

private theorem increment (cl : ∀ i, IsClosed (C i))
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ C i)
    (st : ∀ x ∈ K \ V, StarExact C a j x) :
    ∃ d : X → X → Bit, RFlat d (K \ V) ∧ ∃ l : X → ι → Bit,
      (∀ x ∈ K \ V, InStar C a j x (l x)) ∧
      ∀ i, Prim d (C i \ V) (fun x => l x i) := by
  classical
  let l := fun x => if h : x ∈ K \ V then (st x h).1.choose else fun _ => 0
  have ll (x) (h : x ∈ K \ V) : InStar C a j x (l x) := by
    unfold l
    rw [dif_pos h]
    exact (st x h).1.choose_spec
  let d (x y : X) := if h : y ∈ K then
    l y ((cover y).mp h).choose - l x ((cover y).mp h).choose else 0
  have ev (x y) (hx : x ∈ K \ V) (hy : y ∈ K \ V) (ne : y ∈ nearCells C x)
      (i) (m : y ∈ C i) : d x y = l y i - l x i := by
    unfold d
    rw [dif_pos hy.1]
    exact (st y hy).2 _ _ (ll _ hy) ((ll _ hx).down ne) _ _ ((cover y).mp hy.1).choose_spec m
  refine ⟨d,?_,l,ll,?_⟩
  · intro x hx
    refine ⟨_,nearCells_open cl x,nearCells_self C x,d x,?_⟩
    intro y hy
    have ne := (nearCells_open cl y).mem_nhds (nearCells_self C y)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ne,self_mem_nhdsWithin] with z zy hz
    obtain ⟨i,zi⟩ := (cover z).mp hz.2.1
    rw [ev x z hx hz.2 hz.1 i zi,ev x y hx hy.2 hy.1 i (zy i zi),
      ev y z hy.2 hz.2 zy i zi,sub_sub_sub_cancel_right]
  · intro i x hx
    have sub : C i \ V ⊆ K \ V := fun _ m => ⟨(cover _).mpr ⟨i,m.1⟩,m.2⟩
    have ne := (nearCells_open cl x).mem_nhds (nearCells_self C x)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ne,self_mem_nhdsWithin] with y ny hy
    exact (ev x y (sub hx) (sub hy) ny i hy.1).symm

private theorem fillStar (man : Manifold K) (cl : ∀ i, IsClosed (C i))
    (cv : ∀ i, Convex ℝ (C i)) (full : ∀ i, (interior (C i)).Nonempty)
    (cover : ∀ x, x ∈ K ↔ ∃ i, x ∈ C i) (fin : V.Finite)
    (hit : ∀ i k, a i k → ((C i ∩ C k) \ V).Nonempty)
    (st : ∀ x ∈ K \ V, StarExact C a j x) (x : X) (xk : x ∈ K) :
    ∃ l, InStar C a j x l := by
  by_cases xv : x ∈ V
  · obtain ⟨d,fl,l,ll,prim⟩ := increment cl cover st
    obtain ⟨W,ow,xw,only⟩ := isolated fin x
    have sub : (W ∩ K) \ {x} ⊆ K \ V := fun _ h => ⟨h.1.2,only _ h.1.1 h.2⟩
    obtain ⟨U,op,m,f,hf⟩ := RFlat.chart man xk ow xw (fl.sub sub)
    obtain ⟨r,pos,small⟩ := Metric.isOpen_iff.mp (op.inter ow) x ⟨m,xw⟩
    let B := Metric.ball x r
    let D (i : ι) := (B ∩ C i) \ {x}
    have delta (i) (xi : x ∈ C i) :
        ∃ b, ∀ y ∈ D i, l y i - f y = b := by
      have dv : D i ⊆ C i \ V := fun _ h => ⟨h.1.2,only _ (small h.1.1).2 h.2⟩
      have du : D i ⊆ (U ∩ K) \ {x} :=
        fun _ h => ⟨⟨(small h.1.1).1,(cover _).mpr ⟨i,h.1.2⟩⟩,h.2⟩
      have cn : IsPreconnected (D i) := by
        apply punctured_convex ((convex_ball x r).inter (cv i))
        obtain ⟨p,hp⟩ := full i
        obtain ⟨y,hy,o⟩ := FacetGeometry.near_point
          Metric.isOpen_ball (Metric.mem_ball_self (x := x) pos) p
        rw [interior_inter,Metric.isOpen_ball.interior_eq]
        exact ⟨y,hy,(cv i).openSegment_self_interior_subset_interior xi hp o⟩
      by_cases n : (D i).Nonempty
      · obtain ⟨y,hy⟩ := n
        exact ⟨_,fun z hz => ((prim i).sub dv).agree (hf.sub du) cn hz hy⟩
      · exact ⟨0,fun _ m => (n ⟨_,m⟩).elim⟩
    classical
    let u i := if xi : x ∈ C i then (delta i xi).choose else 0
    have ev (i) (xi : x ∈ C i) (y) (hy : y ∈ D i) : u i = l y i - f y := by
      unfold u
      rw [dif_pos xi]
      exact ((delta i xi).choose_spec _ hy).symm
    refine ⟨u,?_⟩
    intro i k e xi xk'
    obtain ⟨z,⟨zi,zk⟩,zv⟩ := hit _ _ e
    obtain ⟨y,hy,o⟩ := FacetGeometry.near_point
      Metric.isOpen_ball (Metric.mem_ball_self (x := x) pos) z
    have ny : y ≠ x := by
      rintro rfl
      exact zv ((left_mem_openSegment_iff.mp o) ▸ xv)
    have yi := (cv i).openSegment_subset xi zi o
    have yk := (cv k).openSegment_subset xk' zk o
    have yv : y ∈ K \ V := ⟨(cover _).mpr ⟨i,yi⟩,only _ (small hy).2 ny⟩
    rw [ev i xi y ⟨⟨hy,yi⟩,ny⟩,ev k xk' y ⟨⟨hy,yk⟩,ny⟩,sub_sub_sub_cancel_right]
    exact ll _ yv _ _ e yi yk
  · exact (st _ ⟨xk,xv⟩).1

theorem dual : DualTarget := by
  classical
  intro K ι _ C a j V d sc cl cv full cover fin hit st
  have ok := fillStar d.manifold cl cv full cover fin hit st
  let p (i : ι) (x : X) := if h : x ∈ K then (ok x h).choose i else 0
  have lp (x) (hx : x ∈ K) : InStar C a j x (fun i => p i x) := by
    simp only [p,dif_pos hx]
    exact (ok x hx).choose_spec
  have compat (i k : ι) (x y : X) (hx : x ∈ C i ∩ C k) (hy : y ∈ C i ∩ C k) :
      p i y - p i x = p k y - p k x := by
    letI : TopologicalSpace Bit := ⊥
    letI : DiscreteTopology Bit := ⟨rfl⟩
    have eq : p i y - p k y = p i x - p k x := by
      apply ((cv i).inter (cv k)).isPreconnected.constant (f := fun v => p i v - p k v) _ hy hx
      intro v hv
      apply tendsto_const_nhds.congr'
      obtain ⟨W,ow,vw,only⟩ := isolated fin v
      have ne := (nearCells_open cl v).mem_nhds (nearCells_self C v)
      filter_upwards [mem_nhdsWithin_of_mem_nhds ne,
        mem_nhdsWithin_of_mem_nhds (ow.mem_nhds vw),self_mem_nhdsWithin] with z zv zw hz
      by_cases s : z = v
      · subst z; rfl
      have vk := (cover _).mpr ⟨i,hv.1⟩
      have zk := (cover _).mpr ⟨i,hz.1⟩
      have dd : p i v - p i z = p k v - p k z :=
        (st z ⟨zk,only _ zw s⟩).2 _ _ ((lp v vk).down zv) (lp z zk) i k hz.1 hz.2
      change p i v - p k v = p i z - p k z
      rw [sub_eq_iff_eq_add.mp dd]
      abel
    rw [sub_eq_iff_eq_add.mp eq]
    abel
  obtain ⟨g,hg⟩ := primal C p sc cl cv cover compat
  let z (i) := (full i).choose
  refine ⟨fun i => p i (z i) - g (z i),?_⟩
  intro i k e
  obtain ⟨x,⟨xi,xk⟩,_⟩ := hit _ _ e
  have val (n) (xn : x ∈ C n) : p n (z n) - g (z n) = p n x - g x := by
    rw [sub_eq_iff_eq_add.mp (hg n x (z n) xn (interior_subset (full n).choose_spec))]
    abel
  dsimp only
  rw [val i xi,val k xk,sub_sub_sub_cancel_right]
  exact lp _ ((cover _).mpr ⟨i,xi⟩) _ _ e xi xk

#print axioms dual
end PolyHex.Topp
