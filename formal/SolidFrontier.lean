import ReflectionSpace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The topological boundary of a reflection solid

Every support has a positive level. Increasing a ray parameter past
one therefore leaves the solid at any tight point. Finiteness makes
the simultaneous strict inequalities open. The mirror itself imposes
no additional inequality on the full solid.
-/
namespace PolyHex.Reflection
open Set Cubical
noncomputable section

variable {ι : Type*} (P : Supports ι)

theorem support_level_pos (i : ι) : 0 < P.c i :=
  (mul_nonneg P.pos.le (P.up i)).trans_lt (P.inside i)

theorem support_continuous (i : ι) :
    Continuous (fun z : Point => P.n i z.1 + P.a i * |z.2|) :=
  ((P.n i).continuous_of_finiteDimensional.comp continuous_fst).add
    (continuous_const.mul continuous_snd.abs)

theorem solid_closed : IsClosed (solid P) := by
  rw [solid,setOf_forall]
  exact isClosed_iInter (fun i => isClosed_le (support_continuous P i) continuous_const)

theorem solid_convex : Convex ℝ (solid P) := by
  intro x hx y hy a b ha hb tot i
  change P.n i (a • x.1 + b • y.1) + P.a i * |a * x.2 + b * y.2| ≤ P.c i
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have bound := abs_add_le (a * x.2) (b * y.2)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] at bound
  have sum : a * P.c i + b * P.c i = P.c i := by rw [← add_mul,tot,one_mul]
  linarith only [mul_le_mul_of_nonneg_left bound (P.up i),
    mul_le_mul_of_nonneg_left (hx i) ha,mul_le_mul_of_nonneg_left (hy i) hb,sum]

theorem solid_interior_strict {z : Point} (hz : z ∈ interior (solid P)) (i : ι) :
    P.n i z.1 + P.a i * |z.2| < P.c i := by
  have op : IsOpen ((fun t : ℝ => t • z) ⁻¹' interior (solid P)) :=
    isOpen_interior.preimage (continuous_id.smul continuous_const)
  have one : (1 : ℝ) ∈ (fun t : ℝ => t • z) ⁻¹' interior (solid P) := by
    simpa using hz
  have close : (1 : ℝ) ∈ closure (Ioi 1) := by
    rw [closure_Ioi]
    exact (le_refl (1 : ℝ))
  obtain ⟨t,ht,gt⟩ := mem_closure_iff.mp close _ op one
  change 1 < t at gt
  have inside : t • z ∈ solid P := interior_subset ht
  have le := inside i
  change P.n i (t • z.1) + P.a i * |t * z.2| ≤ P.c i at le
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos (zero_lt_one.trans gt)] at le
  refine lt_of_le_of_ne (interior_subset hz i) ?_
  intro eq
  have bound : t * P.c i ≤ P.c i := by
    calc
      _ = t * (P.n i z.1 + P.a i * |z.2|) := congrArg (t * ·) eq.symm
      _ ≤ _ := by linarith only [le]
  exact not_le_of_gt (mul_lt_mul_of_pos_right gt (support_level_pos P i))
    (by rw [one_mul]; exact bound)

theorem tight_iff_surface (z : Point) :
    (z ∈ solid P ∧ ∃ i, P.n i z.1 + P.a i * |z.2| = P.c i) ↔
      z ∈ surface P ∪ mirror '' surface P := by
  constructor
  · rintro ⟨hz,i,tight⟩
    rcases le_total 0 z.2 with hy|hy
    · refine Or.inl ⟨⟨hy,?_⟩,i,?_⟩
      · exact fun j => by simpa only [abs_of_nonneg hy] using hz j
      · rwa [abs_of_nonneg hy] at tight
    · refine Or.inr ⟨(z.1,-z.2),⟨⟨neg_nonneg.mpr hy,?_⟩,i,?_⟩,?_⟩
      · exact fun j => by simpa only [abs_of_nonpos hy] using hz j
      · simpa only [abs_of_nonpos hy] using tight
      · simp [mirror]
  · rintro (⟨⟨hy,hz⟩,i,h⟩|⟨v,⟨⟨hy,hv⟩,i,h⟩,rfl⟩)
    · exact ⟨fun j => by rw [abs_of_nonneg hy]; exact hz j,
        i,by rw [abs_of_nonneg hy]; exact h⟩
    · exact ⟨fun j => by simp only [mirror,abs_neg,abs_of_nonneg hy]; exact hv j,
        i,by simp only [mirror,abs_neg,abs_of_nonneg hy]; exact h⟩

variable [Finite ι]

theorem solid_interior_iff (z : Point) :
    z ∈ interior (solid P) ↔ ∀ i, P.n i z.1 + P.a i * |z.2| < P.c i := by
  refine ⟨solid_interior_strict P,fun hz => ?_⟩
  have op : IsOpen {v : Point | ∀ i, P.n i v.1 + P.a i * |v.2| < P.c i} := by
    rw [setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt (support_continuous P i) continuous_const)
  have sub : {v : Point | ∀ i, P.n i v.1 + P.a i * |v.2| < P.c i} ⊆ solid P :=
    fun _ h i => (h i).le
  exact interior_maximal sub op hz

theorem origin_interior : (0 : Point) ∈ interior (solid P) := by
  rw [solid_interior_iff]
  intro i
  simpa using support_level_pos P i

theorem tight_iff_point_frontier (z : Point) :
    (z ∈ solid P ∧ ∃ i, P.n i z.1 + P.a i * |z.2| = P.c i) ↔ z ∈ frontier (solid P) := by
  rw [frontier,(solid_closed P).closure_eq,mem_diff,solid_interior_iff]
  constructor
  · rintro ⟨hz,i,h⟩
    exact ⟨hz,fun s => (s i).ne h⟩
  · rintro ⟨hz,no⟩
    obtain ⟨i,hi⟩ := not_forall.mp no
    exact ⟨hz,i,le_antisymm (hz i) (le_of_not_gt hi)⟩

theorem point_frontier : frontier (solid P) = surface P ∪ mirror '' surface P := by
  ext z
  exact (tight_iff_point_frontier P z).symm.trans (tight_iff_surface P z)

theorem solid_frontier :
    frontier (flat '' solid P) = flat '' (surface P ∪ mirror '' surface P) := by
  rw [← point_frontier P]
  exact (flat.toContinuousLinearEquiv.toHomeomorph.image_frontier (solid P)).symm

theorem tight_iff_frontier (z : Point) :
    (z ∈ solid P ∧ ∃ i, P.n i z.1 + P.a i * |z.2| = P.c i) ↔
      flat z ∈ frontier (flat '' solid P) := by
  rw [solid_frontier,flat.injective.mem_set_image,tight_iff_surface]

theorem tight_iff_mem_frontier {z : Point} (hz : z ∈ solid P) :
    (∃ i, P.n i z.1 + P.a i * |z.2| = P.c i) ↔ flat z ∈ frontier (flat '' solid P) := by
  rw [← tight_iff_frontier,and_iff_right hz]

#print axioms support_level_pos
#print axioms support_continuous
#print axioms solid_closed
#print axioms solid_convex
#print axioms solid_interior_strict
#print axioms tight_iff_surface
#print axioms solid_interior_iff
#print axioms origin_interior
#print axioms tight_iff_point_frontier
#print axioms point_frontier
#print axioms solid_frontier
#print axioms tight_iff_frontier
#print axioms tight_iff_mem_frontier

end
end PolyHex.Reflection
