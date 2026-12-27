import CubeSides

namespace PolyHex.CubeExample
open Cubical Set Prescribed
noncomputable section

/- A side can be recognized by the point at its center. An inclusion
   between two sides forces both the axis and the endpoint to agree. -/

private def sideCenter (f : Fin 6) : X :=
  fun i => if i = axis f then val (high f) else 1/2

private theorem not_half (b : Bool) : (1/2 : ℝ) ≠ val b := by
  cases b <;> norm_num [val]

private theorem center_on_side (f : Fin 6) : sideCenter f ∈ side f := by
  have bound (i : Fin 3) : 0 ≤ sideCenter f i ∧ sideCenter f i ≤ 1 := by
    unfold sideCenter
    split
    · cases high f <;> norm_num [val]
    · norm_num
  exact ⟨⟨fun i => (bound i).1, fun i => (bound i).2⟩, if_pos rfl⟩

private theorem side_subset {f g : Fin 6} (h : side f ⊆ side g) : f = g := by
  have eq : sideCenter f (axis g) = val (high g) := (h (center_on_side f)).2
  have ax : axis g = axis f := by
    by_contra diff
    rw [sideCenter, if_neg diff] at eq
    exact not_half _ eq
  rw [sideCenter, if_pos ax] at eq
  apply index_unique f g ax.symm
  cases hf : high f <;> cases hg : high g <;> simp [hf, hg, val] at *

theorem side_injective : Function.Injective side :=
  fun _ _ eq => side_subset (fun _ hx => eq ▸ hx)

private theorem coord_mem {x : X} (hx : x ∈ cube) (i : Fin 3) :
    x i ∈ Icc (0 : ℝ) 1 := ⟨hx.1 i, hx.2 i⟩

private theorem endpoint_lock {x y a b : ℝ} (c : Bool)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (ha : 0 < a) (hb : 0 < b) (hab : a+b = 1)
    (he : a*x+b*y = val c) : x = val c := by
  apply mul_left_cancel₀ ha.ne'
  cases c with
  | false =>
    change a*x+b*y = 0 at he
    change a*x = a*0
    rw [mul_zero]
    exact le_antisymm (by linarith only [he, mul_nonneg hb.le hy.1]) (mul_nonneg ha.le hx.1)
  | true =>
    change a*x+b*y = 1 at he
    change a*x = a*1
    exact le_antisymm (mul_le_mul_of_nonneg_left hx.2 ha.le)
      (by linarith only [he, hab, mul_le_mul_of_nonneg_left hy.2 hb.le])

private theorem side_proper (f : Fin 6) : ProperFace cube (side f) := by
  refine ⟨⟨_,center_on_side f⟩, ?_, ?_, ?_⟩
  · intro eq
    have center : (fun _ : Fin 3 => (1/2 : ℝ)) ∈ side f :=
      eq.symm ▸ (interior_subset center_interior)
    exact not_half _ center.2
  · intro x hx y hy a b ha hb hab
    refine ⟨cube_convex hx.1 hy.1 ha hb hab, ?_⟩
    change a*x (axis f) + b*y (axis f) = val (high f)
    rw [hx.2, hy.2, ← add_mul, hab, one_mul]
  · refine ⟨fun _ hx => hx.1, ?_⟩
    intro x hx y hy z hz hs
    obtain ⟨a,b,ha,hb,hab,eq⟩ := hs
    have he : a*x (axis f) + b*y (axis f) = val (high f) :=
      (congrFun eq (axis f)).trans hz.2
    have px := coord_mem hx (axis f)
    have py := coord_mem hy (axis f)
    exact ⟨⟨hx,endpoint_lock _ px py ha hb hab he⟩,
      ⟨hy,endpoint_lock _ py px hb ha ((add_comm _ _).trans hab) ((add_comm _ _).trans he)⟩⟩

/-- A proper face cannot contain any interior point: every segment
    ending there can be extended slightly farther inside the cube. -/
private theorem proper_avoids_interior {S : Set X} (h : ProperFace cube S)
    {z : X} (hz : z ∈ S) : z ∉ interior cube := by
  intro hin
  have rel : z ∈ Assembly.relativeInterior cube := by
    let u : affineSpan ℝ cube := ⟨z, subset_affineSpan ℝ cube (interior_subset hin)⟩
    refine ⟨u, ?_, rfl⟩
    exact interior_maximal (Set.preimage_mono interior_subset)
      (isOpen_interior.preimage continuous_subtype_val) hin
  have radial := Assembly.relative_radial rel
  have ex := h.2.2.2
  apply h.2.1
  refine Set.Subset.antisymm ex.1 ?_
  intro x hx
  rcases radial.extend x hx with eq | ⟨y,hy,hs⟩
  · exact eq.symm ▸ hz
  · exact (ex.2 hx hy hz hs).1

private theorem strict_interior {x : X} (strict : ∀ i, x i ∈ Ioo (0 : ℝ) 1) :
    x ∈ interior cube := by
  let U (i : Fin 3) := {y : X | y i ∈ Ioo (0 : ℝ) 1}
  have op : IsOpen (⋂ i, U i) :=
    isOpen_iInter_of_finite (fun i => isOpen_Ioo.preimage (continuous_apply i))
  refine mem_interior.mpr ⟨⋂ i, U i, ?_, op, mem_iInter.mpr strict⟩
  intro y hy
  have h (i : Fin 3) : y i ∈ Ioo (0 : ℝ) 1 := mem_iInter.mp hy i
  exact ⟨fun i => (h i).1.le, fun i => (h i).2.le⟩

private def half (x y : X) : X := fun i => (x i + y i)/2

private theorem half_mem {S : Set X} (cv : Convex ℝ S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) : half x y ∈ S := by
  have eq : half x y = (1/2 : ℝ) • x + (1/2 : ℝ) • y := by
    funext i
    change (x i + y i) / 2 = 1/2 * x i + 1/2 * y i
    ring
  rw [eq]
  exact cv hx hy (by norm_num) (by norm_num) (by norm_num)

/-- If no side contains a given proper face, one can find a point of
    that face strictly between the two endpoints on each prescribed axis. -/
private theorem strict_axis {S : Set X} (h : ProperFace cube S)
    (none : ¬ ∃ f, S ⊆ side f) (i : Fin 3) :
    ∃ x ∈ S, x i ∈ Ioo (0 : ℝ) 1 := by
  have avoid (b : Bool) : ∃ x ∈ S, x i ≠ val b := by
    obtain ⟨f, hf, hb⟩ := side_index i b
    obtain ⟨x,hx,notin⟩ := Set.not_subset.mp (fun hi => none ⟨f,hi⟩ : ¬ S ⊆ side f)
    refine ⟨x,hx,fun eq => notin ⟨h.2.2.2.1 hx, ?_⟩⟩
    rw [hf,hb,eq]
  obtain ⟨x,hx,hx0⟩ := avoid false
  obtain ⟨y,hy,hy1⟩ := avoid true
  have bx := coord_mem (h.2.2.2.1 hx) i
  have by' := coord_mem (h.2.2.2.1 hy) i
  have px : 0 < x i := lt_of_le_of_ne bx.1 hx0.symm
  have py : y i < 1 := lt_of_le_of_ne by'.2 hy1
  refine ⟨half x y, half_mem h.2.2.1 hx hy, ?_⟩
  change 0 < (x i + y i)/2 ∧ (x i + y i)/2 < 1
  constructor <;> linarith only [px,py,bx.2,by'.1]

/-- Combining these three witnesses by two midpoints would put a point
    of the face strictly inside the cube. -/
private theorem contained_in_side {S : Set X} (h : ProperFace cube S) :
    ∃ f, S ⊆ side f := by
  by_contra none
  obtain ⟨x,hx,sx⟩ := strict_axis h none 0
  obtain ⟨y,hy,sy⟩ := strict_axis h none 1
  obtain ⟨z,hz,sz⟩ := strict_axis h none 2
  have cv := h.2.2.1
  have sub := h.2.2.2.1
  apply proper_avoids_interior h (half_mem cv hx (half_mem cv hy hz))
  apply strict_interior
  intro i
  have bx := coord_mem (sub hx) i
  have by' := coord_mem (sub hy) i
  have bz := coord_mem (sub hz) i
  change 0 < (x i + (y i + z i)/2)/2 ∧ (x i + (y i + z i)/2)/2 < 1
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> constructor <;>
    linarith only [sx.1,sx.2,sy.1,sy.2,sz.1,sz.2,bx.1,bx.2,by'.1,by'.2,bz.1,bz.2]

/-- The six coordinate sides are precisely the maximal proper faces. -/
theorem facet_iff (S : Set X) : Prescribed.Facet cube S ↔ ∃ f, side f = S := by
  constructor
  · intro h
    obtain ⟨f,hf⟩ := contained_in_side h.1
    exact ⟨f, (h.2 _ (side_proper f) hf).symm⟩
  · rintro ⟨f,rfl⟩
    refine ⟨side_proper f, ?_⟩
    intro T ht sub
    obtain ⟨g,hg⟩ := contained_in_side ht
    have eq := side_subset (Set.Subset.trans sub hg)
    subst g
    exact Set.Subset.antisymm sub hg

theorem cube_frontier (x : X) : x ∈ frontier cube ↔ ∃ f, x ∈ side f := by
  rw [cube_closed.frontier_eq]
  constructor
  · rintro ⟨hx,hn⟩
    by_contra none
    have ne (i : Fin 3) (b : Bool) : x i ≠ val b := by
      obtain ⟨f,hf,hb⟩ := side_index i b
      intro eq
      exact none ⟨f,hx,by rw [hf,hb,eq]⟩
    apply hn
    exact strict_interior (fun i => ⟨lt_of_le_of_ne (coord_mem hx i).1 (ne i false).symm,
      lt_of_le_of_ne (coord_mem hx i).2 (ne i true)⟩)
  · rintro ⟨f,hf⟩
    exact ⟨hf.1,proper_avoids_interior (side_proper f) hf⟩

#print axioms side_injective
#print axioms facet_iff
#print axioms cube_frontier

end
end PolyHex.CubeExample
