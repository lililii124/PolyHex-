import Gluing
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Assembly of local meshes in real three-space

A local mesh is indexed by its top-dimensional cells. Common interface
data refer to closed faces of these meshes. A witness on a common edge
or at a common vertex is sufficient there. No dimension or nonemptiness
condition is imposed on the interface between two parents.
-/

namespace PolyHex.Assembly

universe u v

abbrev Point := Fin 3 → ℝ

def seg (x y z : Point) : Prop := z ∈ openSegment ℝ x y

/-- A closed face, allowing the empty face and the entire body. -/
structure Face (A F : Set Point) : Prop where
  closed : IsClosed F
  convex : Convex ℝ F
  extreme : IsExtreme ℝ A F

variable {A B E F : Set Point}

theorem convex_iff : Gluing.Convex seg F ↔ Convex ℝ F := by
  rw [convex_iff_openSegment_subset]
  exact ⟨fun h _ hx _ hy _ hz => h hx hy hz, fun h _ _ _ hx hy hz => h hx hy hz⟩

theorem face_iff :
    Gluing.Face seg A F ↔ Convex ℝ F ∧ IsExtreme ℝ A F := by
  constructor
  · intro h
    exact ⟨convex_iff.mp h.convex, h.subset, fun _ hx _ hy _ hz hs => h.endpoints hx hy hs hz⟩
  · rintro ⟨cv, sub, ends⟩
    exact ⟨sub, convex_iff.mpr cv, fun _ _ _ hx hy hs hz => ends hx hy hz hs⟩

theorem Face.abstractFace (h : Face A F) : Gluing.Face seg A F :=
  face_iff.mpr ⟨h.convex, h.extreme⟩

theorem Face.refl (cl : IsClosed A) (cv : Convex ℝ A) : Face A A :=
  ⟨cl, cv, IsExtreme.rfl⟩

theorem Face.trans (a : Face A E) (e : Face E F) : Face A F :=
  ⟨e.closed, e.convex, a.extreme.trans e.extreme⟩

/-- Face-to-face contact of top cells implies contact of all closed faces. -/
theorem Face.contact (a : Face A E) (b : Face B F)
    (meet : IsExtreme ℝ A (A ∩ B)) : Face E (E ∩ F) where
  closed := a.closed.inter b.closed
  convex := a.convex.inter b.convex
  extreme := by
    refine ⟨Set.inter_subset_left, ?_⟩
    intro x hx y hy z hz hs
    obtain ⟨xb, yb⟩ := meet.2 (a.extreme.1 hx) (a.extreme.1 hy)
      ⟨a.extreme.1 hz.1, b.extreme.1 hz.2⟩ hs
    obtain ⟨xf, yf⟩ := b.extreme.2 xb.2 yb.2 hz.2 hs
    exact ⟨⟨hx,xf⟩, ⟨hy,yf⟩⟩

variable {I : Type u} {J : I → Type v}
  {K : Set Point} {P : I → Set Point} {C : ∀ i, J i → Set Point}

/-- All geometric assumptions on individual meshes are local to one parent. -/
structure Layout (P : I → Set Point) (C : ∀ i, J i → Set Point) : Prop where
  convex : ∀ i a, Convex ℝ (C i a)
  closed : ∀ i a, IsClosed (C i a)
  cover : ∀ i x, x ∈ P i ↔ ∃ a, x ∈ C i a
  meet : ∀ i a b, IsExtreme ℝ (C i a) (C i a ∩ C i b)

/-- Adjoin all closed faces to the list of local cells. -/
def faces (C : ∀ i, J i → Set Point) (i : I) : Gluing.Family Point :=
  fun E => ∃ a, Face (C i a) E

/-- Only one common closed face through each point of a parent intersection
    is required. The witnessing top cells need not be the cells being tested. -/
def Interfaces (P : I → Set Point) (C : ∀ i, J i → Set Point) : Prop :=
  ∀ i j, i ≠ j → ∀ x, x ∈ P i → x ∈ P j →
    ∃ E : Set Point, x ∈ E ∧ (∃ a, Face (C i a) E) ∧ (∃ b, Face (C j b) E)

theorem Layout.mem_faces (h : Layout P C) (i : I) (a : J i) : faces C i (C i a) :=
  ⟨a, Face.refl (h.closed i a) (h.convex i a)⟩

theorem Layout.carrier (h : Layout P C) (i : I) (x : Point) :
    Gluing.carrier (faces C i) x ↔ x ∈ P i := by
  rw [h.cover]
  constructor
  · rintro ⟨E, ⟨a, f⟩, hx⟩
    exact ⟨a, f.extreme.1 hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨_, h.mem_faces i a, ha⟩

theorem Layout.completion (h : Layout P C) (i : I) :
    Gluing.FaceToFace seg (faces C i) where
  convex := by
    rintro E ⟨a, ha⟩
    exact convex_iff.mpr ha.convex
  contact := by
    rintro E F ⟨a, ha⟩ ⟨b, hb⟩
    exact (ha.contact hb (h.meet i a b)).abstractFace

theorem Layout.interface (h : Layout P C) (shared : Interfaces P C) (i j : I) :
    Gluing.Interface (faces C i) (faces C j) (fun E => faces C i E ∧ faces C j E) where
  left := fun _ he => he.1
  right := fun _ he => he.2
  cover := by
    intro x hx hy
    by_cases eq : i = j
    · subst j
      obtain ⟨E, he, ex⟩ := hx
      exact ⟨E, ⟨he, he⟩, ex⟩
    · obtain ⟨E, ex, a, b⟩ :=
        shared i j eq x ((h.carrier i x).mp hx) ((h.carrier j x).mp hy)
      exact ⟨E, ⟨a, b⟩, ex⟩

/-- In particular, arbitrary cross-parent top-cell contacts follow by
    choosing each cell itself as a face. This also covers subfaces. -/
theorem Layout.contact (h : Layout P C) (shared : Interfaces P C)
    (i j : I) (e : faces C i E) (f : faces C j F) : Face E (E ∩ F) := by
  have glued := Gluing.cross_face (h.completion i) (h.completion j)
    (h.interface shared i j) e f
  obtain ⟨cv, ex⟩ := face_iff.mp glued
  obtain ⟨_, a⟩ := e
  obtain ⟨_, b⟩ := f
  exact ⟨a.closed.inter b.closed, cv, ex⟩

#print axioms face_iff
#print axioms Layout.contact

/-- The assembled indices preserve each local cell and its provenance. -/
def body (C : ∀ i, J i → Set Point) (a : Σ i, J i) : Set Point := C a.1 a.2

structure Assembled (K : Set Point) (C : ∀ i, J i → Set Point) : Prop where
  convex : ∀ a, Convex ℝ (body C a)
  closed : ∀ a, IsClosed (body C a)
  cover : ∀ x, x ∈ K ↔ ∃ a, x ∈ body C a
  meet : ∀ a b, IsExtreme ℝ (body C a) (body C a ∩ body C b)

/-- Exact coverage and face-to-face contact for arbitrarily many parents.
    No contact between individual cells of different parents is an input. -/
theorem assemble (h : Layout P C) (shared : Interfaces P C)
    (dest : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i) : Assembled K C where
  convex := fun a => h.convex a.1 a.2
  closed := fun a => h.closed a.1 a.2
  cover := by
    intro x
    rw [dest]
    constructor
    · rintro ⟨i, hx⟩
      obtain ⟨a, ha⟩ := (h.cover i x).mp hx
      exact ⟨⟨i,a⟩, ha⟩
    · rintro ⟨⟨i,a⟩, ha⟩
      exact ⟨i, (h.cover i x).mpr ⟨a, ha⟩⟩
  meet := fun a b => (h.contact shared a.1 b.1
    (h.mem_faces a.1 a.2) (h.mem_faces b.1 b.2)).extreme

theorem Assembled.contact (h : Assembled K C) (a b : Σ i, J i) :
    Face (body C a) (body C a ∩ body C b) :=
  ⟨(h.closed a).inter (h.closed b), (h.convex a).inter (h.convex b), h.meet a b⟩

/-- A prescribed closed face of one local cell remains intact: its
    intersection with every assembled cell is a face on both sides. -/
theorem Assembled.trace (h : Assembled K C) (a : Σ i, J i)
    (given : Face (body C a) F) (b : Σ i, J i) :
    Face F (F ∩ body C b) ∧ Face (body C b) (body C b ∩ F) := by
  have self := Face.refl (h.closed b) (h.convex b)
  exact ⟨given.contact self (h.meet a b), self.contact given (h.meet b a)⟩

/-- A cell meeting an interior point in the relative, segment-extension
    sense must contain the whole prescribed face as one of its faces. -/
theorem Assembled.whole_face (h : Assembled K C) (a : Σ i, J i)
    (given : Face (body C a) F) (b : Σ i, J i)
    {z : Point} (center : Gluing.Radial seg F z) (hit : z ∈ body C b) :
    Face (body C b) F := by
  obtain ⟨left, right⟩ := h.trace a given b
  have sub : F ⊆ body C b := fun x hx =>
    Gluing.radial_inclusion center (fun _ hx => hx) left.abstractFace hit x hx
  rw [Set.inter_eq_self_of_subset_right sub] at right
  exact right

section Counts

variable [Fintype I] [∀ i, Fintype (J i)]

theorem Assembled.closed_target (h : Assembled K C) : IsClosed K := by
  have eq : K = ⋃ a, body C a := by
    ext x
    rw [Set.mem_iUnion, h.cover]
  rw [eq]
  exact isClosed_iUnion_of_finite h.closed

/-- The number of indexed cells is exactly the sum of the local counts. -/
theorem cell_count (J : I → Type v) [∀ i, Fintype (J i)] :
    Fintype.card (Σ i, J i) = ∑ i, Fintype.card (J i) :=
  Fintype.card_sigma

theorem count_bound (cap : I → ℕ) (budget : ∀ i, Fintype.card (J i) ≤ cap i) :
    Fintype.card (Σ i, J i) ≤ ∑ i, cap i := by
  rw [cell_count]
  exact Finset.sum_le_sum (fun i _ => budget i)

theorem uniform_bound (cap : ℕ) (budget : ∀ i, Fintype.card (J i) ≤ cap) :
    Fintype.card (Σ i, J i) ≤ Fintype.card I * cap := by
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul] using
    (count_bound (fun _ => cap) budget)

theorem assemble_bounded (h : Layout P C) (shared : Interfaces P C)
    (dest : ∀ x, x ∈ K ↔ ∃ i, x ∈ P i)
    (cap : I → ℕ) (budget : ∀ i, Fintype.card (J i) ≤ cap i) :
    Assembled K C ∧ IsClosed K ∧ Fintype.card (Σ i, J i) ≤ ∑ i, cap i := by
  have glued := assemble h shared dest
  exact ⟨glued, glued.closed_target, count_bound cap budget⟩

end Counts

#print axioms assemble
#print axioms Assembled.contact
#print axioms Assembled.trace
#print axioms Assembled.whole_face
#print axioms cell_count
#print axioms count_bound
#print axioms uniform_bound
#print axioms assemble_bounded

/-- Relative interior in the affine span, also for edges and points. -/
def relativeInterior (F : Set Point) : Set Point :=
  (↑) '' interior ((↑) ⁻¹' F : Set (affineSpan ℝ F))

/-- Extending a line slightly past a relative interior point gives the
    segment property used by the abstract gluing argument. -/
theorem relative_radial {z : Point} (hz : z ∈ relativeInterior F) :
    Gluing.Radial seg F z := by
  obtain ⟨c, hc, rfl⟩ := hz
  have inside : interior ((↑) ⁻¹' F : Set (affineSpan ℝ F)) ⊆ (↑) ⁻¹' F :=
    interior_subset
  refine ⟨inside hc, ?_⟩
  intro x hx
  right
  have hx' : x ∈ affineSpan ℝ F := subset_affineSpan ℝ F hx
  let line (t : ℝ) : affineSpan ℝ F :=
    ⟨AffineMap.lineMap x (c : Point) t, AffineMap.lineMap_mem t hx' c.property⟩
  have cont : Continuous line := by
    have lin : Continuous (fun t : ℝ => AffineMap.lineMap x (c : Point) t) := by
      simp only [AffineMap.lineMap_apply_module']
      exact (continuous_id.smul continuous_const).add continuous_const
    exact lin.subtype_mk _
  have one : line 1 = c := Subtype.ext (AffineMap.lineMap_apply_one x (c : Point))
  let U := interior ((↑) ⁻¹' F : Set (affineSpan ℝ F))
  have h1 : (1 : ℝ) ∈ line ⁻¹' U := by
    change line 1 ∈ U
    rw [one]
    exact hc
  obtain ⟨l,u,⟨hl,hu⟩,hu'⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((isOpen_interior.preimage cont).mem_nhds h1)
  obtain ⟨t,ht,htu⟩ := exists_between hu
  have tpos : 0 < t := lt_trans zero_lt_one ht
  have htF : (line t : Point) ∈ F :=
    inside (hu' ⟨lt_trans hl ht, htu⟩)
  refine ⟨line t, htF, ?_⟩
  unfold seg
  rw [openSegment_eq_image_lineMap]
  refine ⟨t⁻¹, ⟨inv_pos.mpr tpos, inv_lt_one_of_one_lt₀ ht⟩, ?_⟩
  change AffineMap.lineMap x (AffineMap.lineMap x (c : Point) t) t⁻¹ = (c : Point)
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
      add_sub_cancel_right, smul_smul, inv_mul_cancel₀ tpos.ne', one_smul, sub_add_cancel]

theorem Assembled.preserve_trace (h : Assembled K C) (a : Σ i, J i)
    (given : Face (body C a) F) (b : Σ i, J i)
    (hit : (relativeInterior F ∩ body C b).Nonempty) : Face (body C b) F := by
  obtain ⟨z, hz, hb⟩ := hit
  exact h.whole_face a given b (relative_radial hz) hb

#print axioms relative_radial
#print axioms Assembled.preserve_trace

end PolyHex.Assembly
