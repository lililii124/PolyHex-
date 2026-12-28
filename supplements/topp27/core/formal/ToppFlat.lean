import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
A local potential is specified only through increments in sufficiently
small neighbourhoods. Local integrability on a closed interval or square
implies a global primitive by finite patching. No regularity of the
potentials is required.
-/
namespace PolyHex.Topp
open Set Filter
open scoped unitInterval Topology
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def Prim (d : A → A → ZMod 2) (S : Set A) (f : A → ZMod 2) : Prop :=
  ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, f y - f x = d x y

def ExactOn (d : A → A → ZMod 2) (S : Set A) : Prop := ∃ f, Prim d S f

def Flat (d : A → A → ZMod 2) : Prop :=
  ∀ x, ∃ S, IsOpen S ∧ x ∈ S ∧ ExactOn d S

def pull (d : A → A → ZMod 2) (p : B → A) : B → B → ZMod 2 :=
  fun x y => d (p x) (p y)

variable {d : A → A → ZMod 2} {S T : Set A} {f g : A → ZMod 2}

theorem Prim.sub (h : Prim d S f) (sub : T ⊆ S) : Prim d T f :=
  fun x hx => (h x (sub hx)).filter_mono (nhdsWithin_mono x sub)

theorem ExactOn.sub (h : ExactOn d S) (sub : T ⊆ S) : ExactOn d T := by
  obtain ⟨f,h⟩ := h
  exact ⟨f,h.sub sub⟩

theorem Prim.comp (h : Prim d S f) {p : B → A} {U : Set B}
    (c : ContinuousOn p U) (m : MapsTo p U S) : Prim (pull d p) U (f ∘ p) := by
  intro x hx
  exact ((c x hx).tendsto_nhdsWithin m).eventually (h _ (m hx))

theorem Flat.comp (h : Flat d) {p : B → A} (c : Continuous p) : Flat (pull d p) := by
  intro x
  obtain ⟨U,op,m,f,t⟩ := h (p x)
  exact ⟨_,op.preimage c,m,f ∘ p,t.comp c.continuousOn (mapsTo_preimage p U)⟩

theorem Prim.shift (h : Prim d S f) (b : ZMod 2) : Prim d S (fun x => f x + b) := by
  intro x hx
  filter_upwards [h x hx] with y hy
  simpa only [add_sub_add_right_eq_sub] using hy

theorem Prim.congr (h : Prim d S f) (e : EqOn f g S) : Prim d S g := by
  intro x hx
  filter_upwards [h x hx,self_mem_nhdsWithin] with y hy ym
  rw [← e hx,← e ym,hy]

theorem Prim.agree (hf : Prim d S f) (hg : Prim d S g) (c : IsPreconnected S)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : f x - g x = f y - g y := by
  letI : TopologicalSpace (ZMod 2) := ⊥
  letI : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  apply c.constant (f := fun z => f z - g z) _ hx hy
  intro a ha
  apply tendsto_const_nhds.congr'
  filter_upwards [hf a ha,hg a ha] with b bf bg
  change f a - g a = f b - g b
  rw [sub_eq_iff_eq_add.mp bf,sub_eq_iff_eq_add.mp bg,add_sub_add_left_eq_sub]

theorem Prim.ends (hf : Prim d S f) (hg : Prim d S g) (c : IsPreconnected S)
    {x y} (hx : x ∈ S) (hy : y ∈ S) : f y - f x = g y - g x :=
  by
    have e := hf.agree hg c hy hx
    rw [sub_eq_iff_eq_add.mp e]
    abel

theorem ExactOn.join (hS : ExactOn d S) (hT : ExactOn d T)
    (c : IsPreconnected (S ∩ T))
    (h : ∀ x ∈ S ∪ T, (x ∈ S ∧ S ∈ 𝓝[S ∪ T] x) ∨
      (x ∈ T ∧ T ∈ 𝓝[S ∪ T] x) ∨ x ∈ S ∩ T) :
    ExactOn d (S ∪ T) := by
  classical
  obtain ⟨f,hf⟩ := hS
  obtain ⟨g,hg⟩ := hT
  have aux : ∃ b, ∀ x ∈ S ∩ T, g x + b = f x := by
    by_cases ne : (S ∩ T).Nonempty
    · obtain ⟨x,hx⟩ := ne
      refine ⟨f x - g x,fun y hy => ?_⟩
      rw [(hf.sub inter_subset_left).agree (hg.sub inter_subset_right) c hx hy]
      abel
    · exact ⟨0,fun _ hm => (ne ⟨_,hm⟩).elim⟩
  obtain ⟨b,e⟩ := aux
  let u x := if x ∈ S then f x else g x + b
  have us : Prim d S u := hf.congr (fun x hx => (if_pos hx).symm)
  have ut : Prim d T u := by
    apply (hg.shift b).congr
    intro x hx
    unfold u
    split
    · exact e x ⟨‹_›,hx⟩
    · rfl
  refine ⟨u,fun x hx => ?_⟩
  rcases h x hx with ⟨s,se⟩ | ⟨t,te⟩ | ⟨s,t⟩
  · filter_upwards [se,(eventually_nhdsWithin_iff.mp (us x s)).filter_mono nhdsWithin_le_nhds]
      with y hy e'
    exact e' hy
  · filter_upwards [te,(eventually_nhdsWithin_iff.mp (ut x t)).filter_mono nhdsWithin_le_nhds]
      with y hy e'
    exact e' hy
  · rw [nhdsWithin_union]
    exact ⟨us x s,ut x t⟩

theorem ExactOn.glue (hS : ExactOn d S) (hT : ExactOn d T)
    (cs : IsClosed S) (ct : IsClosed T) (c : IsPreconnected (S ∩ T)) :
    ExactOn d (S ∪ T) := by
  apply hS.join hT c
  intro x hx
  by_cases s : x ∈ S
  · by_cases t : x ∈ T
    · exact .inr (.inr ⟨s,t⟩)
    left
    refine ⟨s, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨Tᶜ,ct.isOpen_compl.mem_nhds t,?_⟩⟩
    rintro y ⟨hy,h|h⟩
    · exact h
    · exact (hy h).elim
  · right; left
    refine ⟨hx.resolve_left s, mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Sᶜ,cs.isOpen_compl.mem_nhds s,?_⟩⟩
    rintro y ⟨hy,h|h⟩
    · exact (hy h).elim
    · exact h

theorem ExactOn.openGlue (hS : ExactOn d S) (hT : ExactOn d T)
    (cs : IsOpen S) (ct : IsOpen T) (c : IsPreconnected (S ∩ T)) :
    ExactOn d (S ∪ T) := by
  apply hS.join hT c
  rintro x (hx|hx)
  · exact .inl ⟨hx,mem_nhdsWithin_of_mem_nhds (cs.mem_nhds hx)⟩
  · exact .inr (.inl ⟨hx,mem_nhdsWithin_of_mem_nhds (ct.mem_nhds hx)⟩)

theorem iccConnected {a b : I} (h : a ≤ b) : IsPreconnected (Icc a b) := by
  let p := fun x : I => max a (min b x)
  have r : range p = Icc a b := by
    ext x
    exact ⟨fun ⟨y,e⟩ => e ▸ (show p y ∈ Icc a b from
      ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩),
      fun hx => ⟨x,by simp only [p,min_eq_right hx.2,max_eq_right hx.1]⟩⟩
  rw [← r]
  exact isPreconnected_range (continuous_const.max (continuous_const.min continuous_id))

private theorem intervals (P : Set I → Prop) (t : ℕ → I) (z : t 0 = 0)
    (mon : Monotone t) (one : ∃ n, ∀ m ≥ n, t m = 1)
    (step : ∀ a b c : I, a ≤ b → b ≤ c → P (Icc a b) → P (Icc b c) → P (Icc a c))
    (small : ∀ n, P (Icc (t n) (t (n+1)))) : P univ := by
  have all (n : ℕ) : P (Icc (t 0) (t (n+1))) := by
    induction n with
    | zero => exact small 0
    | succ n ih => exact step _ _ _ (mon (Nat.zero_le _)) (mon (Nat.le_succ _)) ih (small (n+1))
  obtain ⟨n,m⟩ := one
  have hn := all n
  rwa [z,m _ (Nat.le_succ n),← unitInterval.univ_eq_Icc] at hn

theorem Flat.interval {w : I → I → ZMod 2} (h : Flat w) : ExactOn w univ := by
  choose U op cover loc using h
  have sub : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr ⟨x,cover x⟩
  obtain ⟨t,z,mon,one,small⟩ := exists_monotone_Icc_subset_open_cover_unitInterval op sub
  apply intervals (ExactOn w) t z mon one
  · intro a b c hab hbc left right
    rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact left.glue right isClosed_Icc isClosed_Icc (by
      rw [Icc_inter_Icc,sup_eq_right.mpr hab,inf_eq_left.mpr hbc,Icc_self]
      exact isPreconnected_singleton)
  · intro n
    obtain ⟨i,s⟩ := small n
    exact (loc i).sub s

theorem Flat.square {w : (I × I) → (I × I) → ZMod 2} (h : Flat w) : ExactOn w univ := by
  choose U op cover loc using h
  have sub : univ ⊆ ⋃ i, U i := fun x _ => mem_iUnion.mpr ⟨x,cover x⟩
  obtain ⟨t,z,mon,one,small⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self op sub
  rw [← univ_prod_univ]
  apply intervals (fun S => ExactOn w (S ×ˢ (univ : Set I))) t z mon one
  · intro a b c hab hbc left right
    rw [← Icc_union_Icc_eq_Icc hab hbc,union_prod]
    exact left.glue right (isClosed_Icc.prod isClosed_univ) (isClosed_Icc.prod isClosed_univ) (by
      rw [prod_inter_prod,inter_self,Icc_inter_Icc,sup_eq_right.mpr hab,inf_eq_left.mpr hbc,Icc_self]
      exact isPreconnected_singleton.prod isPreconnected_univ)
  · intro n
    apply intervals (fun S => ExactOn w (Icc (t n) (t (n+1)) ×ˢ S)) t z mon one
    · intro a b c hab hbc left right
      rw [← Icc_union_Icc_eq_Icc hab hbc,prod_union]
      exact left.glue right (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc) (by
        rw [prod_inter_prod,inter_self,Icc_inter_Icc,sup_eq_right.mpr hab,inf_eq_left.mpr hbc,Icc_self]
        exact (iccConnected (mon (Nat.le_succ _))).prod isPreconnected_singleton)
    · intro m
      obtain ⟨i,s⟩ := small n m
      exact (loc i).sub s

end PolyHex.Topp
