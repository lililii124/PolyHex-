import CapInterior
import TrianglePlanes

/-!
# Relative interior of the marked opening

The segment extension property makes all three side inequalities
strict. In the affine plane of the triangle these inequalities define
an open neighborhood of every point of the closed cap.
-/
namespace PolyHex.Prescribed.OpeningChart
open Set Cubical TrianglePlanes
variable {S : Set X} {x : X} {u : X → ℝ} (C : OpeningChart S x u)

theorem cap_relative : C.cap ⊆ Assembly.relativeInterior S := by
  obtain ⟨apex,_,hi⟩ := fourth C.target C.ind
  have bound (w : X) : w ∈ S ↔ (∀ i, d hi i ≤ L hi i w) ∧ L hi 0 w = d hi 0 :=
    (iff_of_eq (congrArg (fun E => w ∈ E) C.hull.symm)).trans (base_test hi w)
  have plane (w : affineSpan ℝ S) : L hi 0 w.val = d hi 0 := by
    refine affineSpan_induction (p := fun z => L hi 0 z = d hi 0) w.property ?_ ?_
    · exact fun z hz => ((bound z).mp hz).2
    · intro a b c z hb hc hz
      simp only [vadd_eq_add,vsub_eq_sub,map_add,map_smul,map_sub,hb,hc,hz,
        sub_self,smul_zero,zero_add]
  let U : Set (affineSpan ℝ S) := {w | ∀ i : Fin 3, d hi i.succ < L hi i.succ w.val}
  have op : IsOpen U := by
    unfold U
    rw [setOf_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const
      ((L hi i.succ).continuous_of_finiteDimensional.comp continuous_subtype_val))
  have sub : U ⊆ (↑) ⁻¹' S := by
    intro w hw
    refine (bound w.val).mpr ⟨?_,plane w⟩
    exact Fin.cases (plane w).ge (fun i => (hw i).le)
  intro z hz
  let c : affineSpan ℝ S := ⟨z,subset_affineSpan ℝ _ (C.cap_sub hz)⟩
  refine ⟨c,interior_maximal sub op ?_,rfl⟩
  intro i
  change d hi i.succ < L hi i.succ z
  have ht : C.target i ∈ S := C.hull.subset (subset_convexHull ℝ _ (mem_range_self i))
  have pos : d hi i.succ < L hi i.succ (C.target i) := by
    rw [← sub_pos,equation]
    have h := bary_vertex hi i.succ i.succ
    rw [Fin.cons_succ,if_pos rfl] at h
    rw [h]
    exact one_pos
  obtain ⟨w,hw,a,b,ha,hb,sum,eq⟩ := C.cap_extend hz ht
  rw [← eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have low := ((bound w).mp hw).1 i.succ
  calc
    d hi i.succ = a * d hi i.succ + b * d hi i.succ := by rw [← add_mul,sum,one_mul]
    _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left pos ha)
      (mul_le_mul_of_nonneg_left low hb.le)

#print axioms cap_relative
end PolyHex.Prescribed.OpeningChart
