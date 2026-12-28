import ToppFlat
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Tactic.Linarith

/-! Homotopy invariance and single-valued integration of local increments. -/
namespace PolyHex.Topp
open Set Filter
open scoped unitInterval Topology
variable {A : Type} [TopologicalSpace A] {d : A → A → ZMod 2}
    {x y z : A} {f g : I → ZMod 2}

theorem Flat.diag (h : Flat d) (a : A) : d a a = 0 := by
  obtain ⟨U,_,m,_,p⟩ := h a
  exact ((p a m).self_of_nhdsWithin m).symm.trans (sub_self _)

theorem Flat.homotopic (h : Flat d) {p q : Path x y} (H : p.Homotopic q)
    (hf : Prim (pull d p) univ f) (hg : Prim (pull d q) univ g) :
    f 1 - f 0 = g 1 - g 0 := by
  obtain ⟨F⟩ := H
  obtain ⟨u,hu⟩ := (h.comp F.continuous).square
  have edge (t : I) : Prim (pull d (F.eval t)) univ (fun s => u (t,s)) :=
    hu.comp (p := fun s => (t,s)) (continuous_const.prod_mk continuous_id).continuousOn
      (mapsTo_univ _ _)
  have left := edge 0
  have right := edge 1
  rw [F.eval_zero] at left
  rw [F.eval_one] at right
  have constant (t : I) (a : A) (e : ∀ s, F (s,t) = a) : u (0,t) = u (1,t) := by
    have ed := hu.comp (p := fun s => (s,t)) (U := univ)
      (continuous_id.prod_mk continuous_const).continuousOn (mapsTo_univ _ _)
    have zz : Prim (pull (pull d F) (fun s => (s,t))) univ (fun _ => 0) := by
      intro v _
      exact Eventually.of_forall fun w => by simp only [pull,e,h.diag,sub_self]
    have eq := ed.agree zz isPreconnected_univ (mem_univ 0) (mem_univ 1)
    simpa only [Function.comp_apply,sub_zero] using eq
  rw [hf.ends left isPreconnected_univ (mem_univ 0) (mem_univ 1),
    hg.ends right isPreconnected_univ (mem_univ 0) (mem_univ 1),
    constant 0 x F.source,constant 1 y F.target]

private noncomputable def lo (t : I) : I := ⟨t.val / 2,by
  constructor <;> linarith only [t.property.1,t.property.2]⟩

private noncomputable def hi (t : I) : I := ⟨(t.val+1) / 2,by
  constructor <;> linarith only [t.property.1,t.property.2]⟩

private theorem left_trace (p : Path x y) (q : Path y z) :
    (p.trans q) ∘ lo = (p : I → A) := by
  funext t
  rw [Function.comp_apply,Path.trans_apply,dif_pos
    (show (lo t).val ≤ 1/2 by dsimp [lo]; linarith only [t.property.2])]
  exact congrArg p (Subtype.ext (by dsimp [lo]; ring))

private theorem right_trace (p : Path x y) (q : Path y z) :
    (p.trans q) ∘ hi = (q : I → A) := by
  funext t
  rw [Function.comp_apply,Path.trans_apply]
  split
  · rename_i h
    have zero : t = 0 := Subtype.ext (by
      change (t : ℝ) = 0
      dsimp [hi] at h
      linarith only [t.property.1,h])
    subst t
    rw [q.source]
    refine Eq.trans ?_ p.target
    exact congrArg p (Subtype.ext (by norm_num [hi]))
  · exact congrArg q (Subtype.ext (by dsimp [hi]; ring))

theorem prim_trans {p : Path x y} {q : Path y z} {u : I → ZMod 2}
    (hf : Prim (pull d p) univ f) (hg : Prim (pull d q) univ g)
    (hu : Prim (pull d (p.trans q)) univ u) :
    u 1 - u 0 = (f 1 - f 0) + (g 1 - g 0) := by
  have lc : Continuous lo :=
    (continuous_subtype_val.div_const _).subtype_mk _
  have hc : Continuous hi :=
    ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _
  have a := hu.comp (U := univ) lc.continuousOn (mapsTo_univ _ _)
  have b := hu.comp (U := univ) hc.continuousOn (mapsTo_univ _ _)
  change Prim (pull d ((p.trans q) ∘ lo)) _ _ at a
  change Prim (pull d ((p.trans q) ∘ hi)) _ _ at b
  rw [left_trace] at a
  rw [right_trace] at b
  rw [hf.ends a isPreconnected_univ (mem_univ 0) (mem_univ 1),
    hg.ends b isPreconnected_univ (mem_univ 0) (mem_univ 1)]
  have e₀ : lo 0 = 0 := Subtype.ext (by norm_num [lo])
  have e₁ : hi 1 = 1 := Subtype.ext (by norm_num [hi])
  have em : lo 1 = hi 0 := Subtype.ext (by norm_num [lo,hi])
  simp only [Function.comp_apply,e₀,e₁,em]
  abel

def Integrates (d : A → A → ZMod 2) (u : A → ZMod 2) : Prop :=
  ∀ {x y : A} (p : Path x y) (f : I → ZMod 2), Prim (pull d p) univ f →
    f 1 - f 0 = u y - u x

theorem Flat.integrate (h : Flat d) (sc : SimplyConnectedSpace A) :
    ∃ u, Integrates d u := by
  letI : SimplyConnectedSpace A := sc
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let p (x : A) := PathConnectedSpace.somePath a x
  choose f hf using fun x => (h.comp (p x).continuous).interval
  refine ⟨fun x => f x 1 - f x 0,?_⟩
  intro x y q g hg
  obtain ⟨l,hl⟩ := (h.comp ((p x).trans q).continuous).interval
  have eq := h.homotopic (SimplyConnectedSpace.paths_homotopic ((p x).trans q) (p y)) hl (hf y)
  rw [prim_trans (hf x) hg hl] at eq
  dsimp only
  rw [← eq]
  abel

#print axioms Flat.integrate
end PolyHex.Topp
