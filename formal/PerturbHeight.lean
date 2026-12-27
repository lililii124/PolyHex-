import GenericHeight

/-!
# Perturbing planar fan heights without changing the guards

For every nonempty base, a pointwise continuous interpolation corrects
its supporting function at the one or two endpoints. The remaining
conditions are finitely many strict inequalities. Thus admissible
heights form an open set in the product topology.
-/
namespace PolyHex.Prescribed.PlanarFan
open Set Cubical

variable {I : Type} (P : PlanarFan I)

private theorem distinguish {v x : X} (ne : x ≠ v) :
    ∃ L : X →ᵃ[ℝ] ℝ, L v = 0 ∧ L x = 1 := by
  have diff : ∃ k, x k ≠ v k := by
    by_contra! eq
    exact ne (funext eq)
  obtain ⟨k,hk⟩ := diff
  let A : X →ₗ[ℝ] ℝ := LinearMap.proj k
  let L := A.toAffineMap - AffineMap.const ℝ X (v k)
  refine ⟨(x k - v k)⁻¹ • L,?_,?_⟩
  · change (x k - v k)⁻¹ * (v k - v k) = 0
    rw [sub_self,mul_zero]
  · change (x k - v k)⁻¹ * (x k - v k) = 1
    exact inv_mul_cancel₀ (sub_ne_zero.mpr hk)

private theorem correction (i : I) (ne : (P.B i).Nonempty) :
    ∃ D : (X → ℝ) → (X →ᵃ[ℝ] ℝ),
      (∀ x, Continuous (fun h => D h x)) ∧ (∀ x, D 0 x = 0) ∧
      (∀ h, D h P.v = 0) ∧ ∀ h x, x ∈ P.tips → x ∈ P.B i → D h x = h x := by
  rcases P.base_cases i ne with ⟨a,ha,one⟩|⟨a,_,b,_,diff,two⟩
  · obtain ⟨L,e,f⟩ := distinguish (show a ≠ P.v from fun eq => P.missing (eq ▸ ha))
    refine ⟨fun h => h a • L,?_,?_,?_,?_⟩
    · intro x
      exact (continuous_apply a).mul continuous_const
    · intro x
      exact zero_mul (L x)
    · intro h
      change h a * L P.v = 0
      rw [e,mul_zero]
    · intro h x _ hx
      rw [one,mem_singleton_iff] at hx
      subst x
      change h a * L a = _
      rw [f,mul_one]
  · have ha : a ∈ P.B i := two.symm.subset (left_mem_segment ℝ a b)
    have hb : b ∈ P.B i := two.symm.subset (right_mem_segment ℝ a b)
    obtain ⟨L,e⟩ := interpolation_basis (P.side_independent i ha hb diff)
    refine ⟨fun h => h a • L 1 + h b • L 2,?_,?_,?_,?_⟩
    · intro x
      exact ((continuous_apply a).mul continuous_const).add
        ((continuous_apply b).mul continuous_const)
    · intro x
      change 0 * L 1 x + 0 * L 2 x = 0
      simp
    · intro h
      change h a * L 1 (![P.v,a,b] 0) + h b * L 2 (![P.v,a,b] 0) = 0
      simp (config := {decide := true}) only [e,if_false,mul_zero,add_zero]
    · intro h x hx hi
      have ex := P.tip_extreme i hx hi
      rw [two,← convexHull_pair] at ex
      have ends : x ∈ ({a,b} : Set X) := extremePoints_convexHull_subset ex
      rw [mem_insert_iff,mem_singleton_iff] at ends
      rcases ends with hxa|hxb
      · subst x
        change h a * L 1 (![P.v,a,b] 1) + h b * L 2 (![P.v,a,b] 1) = h a
        simp (config := {decide := true}) only [e,if_true,if_false,mul_zero,mul_one,add_zero]
      · subst x
        change h a * L 1 (![P.v,a,b] 2) + h b * L 2 (![P.v,a,b] 2) = h b
        simp (config := {decide := true}) only [e,if_true,if_false,mul_zero,mul_one,zero_add]

private def accepts (i : I) : Set (X → ℝ) := { h | (P.B i).Nonempty →
  ∃ f : X →ᵃ[ℝ] ℝ, f P.v = 0 ∧ (∀ x ∈ P.tips, x ∈ P.B i → f x = h x) ∧
    ∀ x ∈ P.tips, x ∉ P.B i → f x < h x }

private theorem accepts_open (i : I) : IsOpen (P.accepts i) := by
  by_cases ne : (P.B i).Nonempty
  · obtain ⟨D,cd,zero,apex,rim⟩ := P.correction i ne
    apply isOpen_iff_mem_nhds.mpr
    intro h hh
    obtain ⟨f,hf,eq,below⟩ := hh ne
    let F : (X → ℝ) → (X →ᵃ[ℝ] ℝ) := fun g => f + D (g - h)
    let U : X → Set (X → ℝ) := fun x => {g | F g x < g x}
    have op : IsOpen (⋂ x ∈ P.tips \ P.B i, U x) := by
      apply (P.tips_finite.diff _).isOpen_biInter
      intro x _
      have ct : Continuous (fun g => F g x) :=
        continuous_const.add ((cd x).comp (continuous_id.sub continuous_const))
      exact isOpen_lt ct (continuous_apply x)
    have hit : h ∈ ⋂ x ∈ P.tips \ P.B i, U x := by
      refine mem_iInter₂.mpr ?_
      intro x hx
      change f x + D (h-h) x < h x
      rw [sub_self,zero,add_zero]
      exact below x hx.1 hx.2
    refine Filter.mem_of_superset (op.mem_nhds hit) ?_
    intro g hg _
    refine ⟨F g,?_,?_,?_⟩
    · change f P.v + D (g-h) P.v = 0
      rw [hf,apex,add_zero]
    · intro x hx hi
      change f x + D (g-h) x = g x
      rw [eq x hx hi,rim _ x hx hi,Pi.sub_apply,add_sub_cancel]
    · exact fun x hx hi => mem_iInter₂.mp hg x ⟨hx,hi⟩
  · simp [accepts,ne]

theorem guard_open [Finite I] : IsOpen {h | P.Guard h} := by
  have eq : {h | P.Guard h} = ⋂ i, P.accepts i := by
    ext h
    rw [mem_iInter]
    rfl
  rw [eq]
  exact isOpen_iInter_of_finite P.accepts_open

theorem perturb [Finite I] (h : X → ℝ) (g : P.Guard h) :
    ∃ h', P.Guard h' ∧ Generic P.tips h' := by
  obtain ⟨h',gen,guard⟩ := (generic_dense P.tips_finite P.tips_planar).exists_mem_open
    P.guard_open ⟨h,g⟩
  exact ⟨h',guard,gen⟩

#print axioms guard_open
#print axioms perturb

end PolyHex.Prescribed.PlanarFan
