import FanHeight
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Supporting an arbitrary height function on a finite point set

Start with any affine minorant. If the tight constraints do not determine
its value at x, move along an improving direction which preserves them
until a new constraint is tight. There are just finitely many determined
values. At an optimum a separating functional would give another improving
direction unless x lies in the convex hull of the tight points.
-/
namespace PolyHex.Prescribed.LowerDual
open Set Cubical

abbrev Form := X →ᵃ[ℝ] ℝ

def Under (V : Set X) (h : X → ℝ) (f : Form) := ∀ y ∈ V, f y ≤ h y
def Tight (V : Set X) (h : X → ℝ) (f : Form) := {y ∈ V | f y = h y}

def Fixed (V : Set X) (x : X) := ∀ d : Form, (∀ a ∈ V, d a = 0) → d x ≤ 0

variable {V : Set X} {h : X → ℝ} {f d : Form} {x : X}

theorem tight_sub : Tight V h f ⊆ V := fun _ hy => hy.1

/-- The first positive step hitting a new constraint is attained. -/
theorem move (fin : V.Finite) (hx : x ∈ convexHull ℝ V)
    (hf : Under V h f) (dx : 0 < d x) (stay : ∀ a ∈ Tight V h f, d a ≤ 0) :
    ∃ g, Under V h g ∧ f x < g x ∧ (∃ a ∈ Tight V h g, a ∉ Tight V h f) ∧
      ∀ a ∈ Tight V h f, d a = 0 → a ∈ Tight V h g := by
  let A := {a ∈ V | 0 < d a}
  have fa : A.Finite := fin.subset (fun _ ha => ha.1)
  have na : A.Nonempty := by
    by_contra none
    have incl : V ⊆ d ⁻¹' Iic 0 := fun a ha => le_of_not_gt (fun pos => none ⟨a,ha,pos⟩)
    exact (not_le.mpr dx) (convexHull_min incl ((convex_Iic _).affine_preimage d) hx)
  obtain ⟨a,ha,least⟩ := A.exists_min_image (fun y => (h y - f y) / d y) fa na
  have fresh : a ∉ Tight V h f := fun hit => (not_le.mpr ha.2) (stay _ hit)
  have diff : f a < h a := (hf a ha.1).lt_of_ne (fun e => fresh ⟨ha.1,e⟩)
  let t := (h a - f a) / d a
  have pt : 0 < t := div_pos (sub_pos.mpr diff) ha.2
  refine ⟨f + t • d,?_,?_,⟨a,⟨ha.1,?_⟩,fresh⟩,?_⟩
  · intro y hy
    change f y + t * d y ≤ h y
    by_cases pos : 0 < d y
    · have ly : t ≤ (h y - f y) / d y := least y ⟨hy,pos⟩
      linarith only [(le_div_iff₀ pos).mp ly]
    · exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos pt.le (le_of_not_gt pos))).trans (hf y hy)
  · exact lt_add_of_pos_right _ (mul_pos pt dx)
  · change f a + (h a - f a) / d a * d a = h a
    rw [div_mul_cancel₀ _ ha.2.ne',add_sub_cancel]
  · intro y hy zero
    refine ⟨hy.1,?_⟩
    change f y + t * d y = h y
    rw [zero,mul_zero,add_zero,hy.2]

theorem fix_value (fin : V.Finite) (hx : x ∈ convexHull ℝ V) (hf : Under V h f) :
    ∃ g, Under V h g ∧ Fixed (Tight V h g) x ∧ f x ≤ g x := by
  generalize hn : (V \ Tight V h f).ncard = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases hfrozen : Fixed (Tight V h f) x
    · exact ⟨f,hf,hfrozen,le_rfl⟩
    unfold Fixed at hfrozen
    push_neg at hfrozen
    obtain ⟨d,keep,pos⟩ := hfrozen
    obtain ⟨g,hg,higher,⟨a,new,old⟩,inc⟩ :=
      move fin hx hf pos (fun y hy => (keep y hy).le)
    have strict : V \ Tight V h g ⊂ V \ Tight V h f := by
      refine ⟨fun y hy => ⟨hy.1,fun z => hy.2 (inc y z (keep y z))⟩,?_⟩
      exact fun rev => (rev (show a ∈ V \ Tight V h f from ⟨new.1,old⟩)).2 new
    have lt := ncard_lt_ncard strict (fin.subset diff_subset)
    rw [hn] at lt
    obtain ⟨p,hp,fix,le⟩ := ih _ lt hg rfl
    exact ⟨p,hp,fix,higher.le.trans le⟩

def Values (V : Set X) (h : X → ℝ) (x : X) : Set ℝ :=
  {z | ∃ f, Under V h f ∧ Fixed (Tight V h f) x ∧ f x = z}

theorem fixed_unique {g : Form} (ff : Fixed (Tight V h f) x)
    (fg : Fixed (Tight V h g) x) (e : Tight V h f = Tight V h g) : f x = g x := by
  apply le_antisymm
  · exact sub_nonpos.mp (ff (f-g) (fun y hy =>
      sub_eq_zero.mpr (hy.2.trans (e.subset hy).2.symm)))
  · exact sub_nonpos.mp (fg (g-f) (fun y hy =>
      sub_eq_zero.mpr (hy.2.trans (e.symm.subset hy).2.symm)))

theorem finite_values (fin : V.Finite) (h : X → ℝ) (x : X) : (Values V h x).Finite := by
  let U := Values V h x
  have witness (u : ↥U) : ∃ f, Under V h f ∧ Fixed (Tight V h f) x ∧ f x = u.val := u.property
  choose p hp using witness
  let i : ↥U → ↥(𝒫 V) := fun u => ⟨Tight V h (p u),tight_sub⟩
  have hi : Function.Injective i := by
    intro u v e
    apply Subtype.ext
    exact (hp u).2.2.symm.trans ((fixed_unique (hp u).2.1 (hp v).2.1
      (congrArg Subtype.val e)).trans (hp v).2.2)
  letI := fin.powerset.to_subtype
  exact Finite.of_injective i hi

theorem optimum (fin : V.Finite) (h : X → ℝ) (hx : x ∈ convexHull ℝ V) :
    ∃ f, Under V h f ∧ ∀ g, Under V h g → g x ≤ f x := by
  obtain ⟨u,_,least⟩ := V.exists_min_image h fin (convexHull_nonempty_iff.mp ⟨x,hx⟩)
  obtain ⟨p,hp,fp,_⟩ := fix_value fin hx (f:=AffineMap.const ℝ X (h u)) least
  obtain ⟨z,⟨f,hf,_,rfl⟩,best⟩ := (Values V h x).exists_max_image id (finite_values fin h x)
    ⟨p x,p,hp,fp,rfl⟩
  refine ⟨f,hf,?_⟩
  intro g hg
  obtain ⟨q,hq,fq,up⟩ := fix_value fin hx hg
  exact up.trans (best (q x) ⟨q,hq,fq,rfl⟩)

theorem support (fin : V.Finite) (h : X → ℝ) (hx : x ∈ convexHull ℝ V) :
    ∃ f, Under V h f ∧ x ∈ convexHull ℝ (Tight V h f) := by
  obtain ⟨f,hf,best⟩ := optimum fin h hx
  refine ⟨f,hf,?_⟩
  by_contra miss
  obtain ⟨L,c,low,high⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (fin.subset tight_sub).isClosed_convexHull miss
  let d : Form := L.toLinearMap.toAffineMap - AffineMap.const ℝ X c
  have push : 0 < d x := sub_pos.mpr high
  have stay : ∀ a ∈ Tight V h f, d a ≤ 0 :=
    fun a ha => sub_nonpos.mpr (low a (subset_convexHull ℝ _ ha)).le
  obtain ⟨g,hg,up,_⟩ := move fin hx hf push stay
  exact (not_le.mpr up) (best g hg)

#print axioms tight_sub
#print axioms move
#print axioms fix_value
#print axioms fixed_unique
#print axioms finite_values
#print axioms optimum
#print axioms support

end PolyHex.Prescribed.LowerDual
