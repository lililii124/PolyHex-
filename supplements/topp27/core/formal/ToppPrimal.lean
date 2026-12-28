import ToppPath
import ToppTarget
import Puncture
import Mathlib.Analysis.Convex.Contractible

/-!
Local primitives on a finite closed convex cover of a simply connected set.
The increments need agree only inside pairwise intersections.
-/
namespace PolyHex.Topp
open Set Filter Cubical
open scoped Topology unitInterval

def RFlat (d : X → X → Bit) (S : Set X) : Prop :=
  ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ ExactOn d (U ∩ S)

variable {d : X → X → Bit} {S T : Set X} {x y : X}

theorem RFlat.sub (h : RFlat d S) (s : T ⊆ S) : RFlat d T := by
  intro x xt
  obtain ⟨U,op,m,l⟩ := h _ (s xt)
  exact ⟨U,op,m,l.sub (inter_subset_inter_right _ s)⟩

theorem RFlat.flat (h : RFlat d S) : Flat (pull d (Subtype.val : ↥S → X)) := by
  intro x
  obtain ⟨U,op,m,f,l⟩ := h x x.property
  exact ⟨_,op.preimage continuous_subtype_val,m,f ∘ Subtype.val,
    l.comp continuous_subtype_val.continuousOn (fun a ha => ⟨ha,a.property⟩)⟩

theorem RFlat.integrate (h : RFlat d S) (sc : SimplyConnectedSpace (↥S)) :
    ∃ u : X → Bit, ∀ U, U ⊆ S → Convex ℝ U → ∀ f, Prim d U f →
      ∀ x ∈ U, ∀ y ∈ U, u y - u x = f y - f x := by
  classical
  obtain ⟨u,hu⟩ := h.flat.integrate sc
  refine ⟨fun x => if a : x ∈ S then u ⟨x,a⟩ else 0,?_⟩
  intro U sub cv f hf x hx y hy
  let g : I → X := fun t => (1 - t.val) • x + t.val • y
  have gc : Continuous g := ((continuous_const.sub continuous_subtype_val).smul
    continuous_const).add (continuous_subtype_val.smul continuous_const)
  have gs (t : I) : g t ∈ U :=
    cv hx hy (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel _ _)
  have g0 : g 0 = x := by simp [g]
  have g1 : g 1 = y := by simp [g]
  let p : Path (⟨x,sub hx⟩ : ↥S) ⟨y,sub hy⟩ :=
    { toFun := fun t => ⟨_,sub (gs t)⟩
      continuous_toFun := gc.subtype_mk _
      source' := Subtype.ext g0
      target' := Subtype.ext g1 }
  have ev := hu p (f ∘ g) (hf.comp gc.continuousOn (fun t _ => gs t))
  simp only [Function.comp_apply,g1,g0] at ev
  dsimp only
  rw [dif_pos (sub hy),dif_pos (sub hx)]
  exact ev.symm

theorem RFlat.convex (h : RFlat d S) (cv : Convex ℝ S) : ExactOn d S := by
  by_cases n : S.Nonempty
  · letI := cv.contractibleSpace n
    obtain ⟨u,hu⟩ := h.integrate (by infer_instance)
    refine ⟨u,?_⟩
    intro x hx
    obtain ⟨U,op,m,f,hf⟩ := h x hx
    obtain ⟨r,pos,small⟩ := Metric.isOpen_iff.mp op x m
    have ball : Convex ℝ (Metric.ball x r) := by
      have a := (normSeminorm ℝ X).convex_ball x r
      rwa [ball_normSeminorm] at a
    have b := Metric.mem_ball_self (x := x) pos
    have same := hu _ inter_subset_right (ball.inter cv) f
      (hf.sub (inter_subset_inter_left _ small)) x ⟨b,hx⟩
    have ev := eventually_nhdsWithin_iff.mp (hf x ⟨m,hx⟩)
    apply eventually_nhdsWithin_iff.mpr
    filter_upwards [Metric.ball_mem_nhds x pos,ev] with y by' ey hy
    exact (same y ⟨by',hy⟩).trans (ey ⟨small by',hy⟩)
  · exact ⟨fun _ => 0,fun x hx => (n ⟨x,hx⟩).elim⟩

variable {ι : Type} [Finite ι] {C : ι → Set X}

def nearCells (C : ι → Set X) (x : X) : Set X :=
  {y | ∀ i, y ∈ C i → x ∈ C i}

theorem nearCells_open (cl : ∀ i, IsClosed (C i)) (x : X) : IsOpen (nearCells C x) := by
  have e : nearCells C x = (⋃ i : {j // x ∉ C j}, C i.val)ᶜ := by
    ext y
    constructor
    · intro h u
      obtain ⟨i,hi⟩ := mem_iUnion.mp u
      exact i.property (h i hi)
    · intro h i hi
      exact by_contra fun m => h (mem_iUnion.mpr ⟨⟨i,m⟩,hi⟩)
  rw [e]
  exact (isClosed_iUnion_of_finite fun i : {j // x ∉ C j} => cl i.val).isOpen_compl

omit [Finite ι] in
theorem nearCells_self (C : ι → Set X) (x : X) : x ∈ nearCells C x := fun _ h => h

theorem primal : PrimalTarget := by
  classical
  intro K ι _ C p sc cl cv cover eq
  let val := fun x y : X => if h : y ∈ K then
    p ((cover y).mp h).choose y - p ((cover y).mp h).choose x else 0
  have evaluation (x y) (hy : y ∈ nearCells C x) (i : ι) (hx : x ∈ C i) (m : y ∈ C i) :
      val x y = p i y - p i x := by
    have k := (cover y).mpr ⟨i,m⟩
    have a := ((cover y).mp k).choose_spec
    unfold val
    rw [dif_pos k]
    exact eq _ _ _ _ ⟨hy _ a,hx⟩ ⟨a,m⟩
  have flat : RFlat val K := by
    intro x _
    refine ⟨_,nearCells_open cl x,nearCells_self C x,val x,?_⟩
    intro y hy
    have ne := (nearCells_open cl y).mem_nhds (nearCells_self C y)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ne,self_mem_nhdsWithin] with z zy hz
    obtain ⟨i,zi⟩ := (cover z).mp hz.2
    have yi := zy i zi
    have xi := hy.1 i yi
    rw [evaluation x z hz.1 i xi zi,evaluation x y hy.1 i xi yi,
      evaluation y z zy i yi zi,sub_sub_sub_cancel_right]
  obtain ⟨u,hu⟩ := flat.integrate sc
  refine ⟨u,fun i x y hx hy => hu (C i) (fun z hz => (cover z).mpr ⟨i,hz⟩)
    (cv i) (p i) ?_ x hx y hy⟩
  intro z hz
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [(nearCells_open cl z).mem_nhds (nearCells_self C z)] with w hw m
  exact (evaluation _ _ hw i hz m).symm

#print axioms primal
end PolyHex.Topp
