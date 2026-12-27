import FanInterpolation
import FanHeight

/-!
# Generic heights on a finite planar set

At a fourth point, evaluation of an affine interpolant depends continuously
on the heights at the first three points. The coincidence set has empty
interior since the fourth height may be varied independently.
-/

namespace PolyHex.Prescribed
open Set Cubical
variable {s t : Fin 3 → X} {V : Set X} {x : X}

private theorem eval_span (mem : x ∈ affineSpan ℝ V) :
    ∃ E : (X → ℝ) → ℝ, Continuous E ∧
      (∀ (f : X →ᵃ[ℝ] ℝ) (h : X → ℝ), EqOn f h V → f x = E h) ∧
      ∀ g h : X → ℝ, EqOn g h V → E g = E h := by
  refine affineSpan_induction (p:=fun z => ∃ E : (X → ℝ) → ℝ, Continuous E ∧
    (∀ (f : X →ᵃ[ℝ] ℝ) (h : X → ℝ), EqOn f h V → f z = E h) ∧
    ∀ g h : X → ℝ, EqOn g h V → E g = E h) mem ?_ ?_
  · intro a ha
    exact ⟨fun h => h a,continuous_apply a,fun _ _ e => e ha,fun _ _ e => e ha⟩
  · intro r a b c ha hb hc
    obtain ⟨A,oa,fa,ea⟩ := ha
    obtain ⟨B,ob,fb,eb⟩ := hb
    obtain ⟨C,oc,fc,ec⟩ := hc
    refine ⟨fun h => r • (A h -ᵥ B h) +ᵥ C h,
      ((oa.sub ob).const_smul r).add oc,?_,?_⟩
    · intro f h e
      rw [AffineMap.map_vadd,map_smul,AffineMap.linearMap_vsub,fa f h e,fb f h e,fc f h e]
    · intro g h e
      simp only [ea g h e,eb g h e,ec g h e]

private theorem avoid_fourth (mem : x ∈ affineSpan ℝ V) (miss : x ∉ V) :
    ∃ U : Set (X → ℝ), IsOpen U ∧ Dense U ∧
      ∀ h ∈ U, ∀ f : X →ᵃ[ℝ] ℝ, EqOn f h V → f x ≠ h x := by
  classical
  obtain ⟨E,cont,val,agree⟩ := eval_span mem
  refine ⟨{h | E h ≠ h x},isOpen_ne_fun cont (continuous_apply x),?_,?_⟩
  · apply dense_iff_inter_open.mpr
    rintro U op ⟨h,hh⟩
    by_cases eq : E h = h x
    · let G : ℝ → X → ℝ := fun r a => if a = x then h x + r else h a
      have cg : Continuous G := by
        apply continuous_pi
        intro a
        by_cases ha : a = x
        · simp only [G,if_pos ha]
          exact continuous_const.add continuous_id
        · simp only [G,if_neg ha]
          exact continuous_const
      have hz : G 0 = h := by
        funext a
        by_cases e : a = x <;> simp [G,e]
      have h0 : 0 ∈ G ⁻¹' U := by rw [mem_preimage,hz]; exact hh
      obtain ⟨r,hr,inside⟩ := Metric.isOpen_iff.mp (op.preimage cg) 0 h0
      obtain ⟨d,hd,small⟩ := exists_between hr
      have hit : d ∈ Metric.ball 0 r := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hd]
        exact small
      have same : EqOn (G d) h V := by
        intro a ha
        have diff : a ≠ x := by rintro rfl; exact miss ha
        exact if_neg diff
      refine ⟨G d,inside hit,?_⟩
      change E (G d) ≠ G d x
      rw [agree _ _ same,eq]
      simpa only [G,if_pos rfl] using (lt_add_of_pos_right (h x) hd).ne
    · exact ⟨h,hh,eq⟩
  · intro h hh f e
    rw [val f h e]
    exact hh

private theorem dense_finite {J : Type} {A : Set J} (fin : A.Finite)
    (test : J → (X → ℝ) → Prop)
    (good : ∀ i ∈ A, ∃ U : Set (X → ℝ), IsOpen U ∧ Dense U ∧ ∀ h ∈ U, test i h) :
    Dense {h | ∀ i ∈ A, test i h} := by
  refine fin.induction_on (C:=fun A =>
    (∀ i ∈ A, ∃ U : Set (X → ℝ), IsOpen U ∧ Dense U ∧ ∀ h ∈ U, test i h) →
    Dense {h | ∀ i ∈ A, test i h}) ?_ ?_ good
  · simp
  · intro i A _ _ ih good
    obtain ⟨U,op,dense,sub⟩ := good i (mem_insert _ _)
    have old := ih (fun j hj => good j (mem_insert_of_mem _ hj))
    refine (dense.inter_of_isOpen_left old op).mono ?_
    rintro h ⟨hu,rest⟩ j (rfl|hj)
    · exact sub _ hu
    · exact rest j hj

theorem generic_dense (fin : V.Finite) (pl : V ⊆ Tri s) :
    Dense {h | Generic V h} := by
  let A : Set ((Fin 3 → X) × X) := {p |
    (AffineIndependent ℝ p.1 ∧ range p.1 ⊆ V) ∧ p.2 ∈ V ∧ p.2 ∉ range p.1}
  have ft : {t : Fin 3 → X | ∀ i, t i ∈ V}.Finite :=
    Set.Finite.pi' (t:=fun _ : Fin 3 => V) (fun _ => fin)
  have finite : A.Finite :=
    (ft.prod fin).subset (fun _ hp => ⟨fun i => hp.1.2 (mem_range_self i),hp.2.1⟩)
  let test := fun (p : (Fin 3 → X) × X) (h : X → ℝ) =>
    ∀ f : X →ᵃ[ℝ] ℝ, EqOn f h (range p.1) → f p.2 ≠ h p.2
  have all : Dense {h | ∀ p ∈ A, test p h} := by
    apply dense_finite finite test
    intro p hp
    exact avoid_fourth (plane_sub hp.1.1 (hp.1.2.trans pl) (pl hp.2.1)) hp.2.2
  refine all.mono ?_
  intro h hh t f lower a ha eq
  by_contra miss
  have sub : EqOn f h (range t) := by
    rintro _ ⟨j,rfl⟩
    exact lower.2.2.2 j
  exact hh (t,a) ⟨⟨lower.1,lower.2.1⟩,ha,miss⟩ f sub eq

#print axioms generic_dense

end PolyHex.Prescribed
