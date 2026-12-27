import StrictQuadrangle
import QuadNet
import IncidentQuad

/-!
# Literal contacts of prescribed faces

A proper convex extreme subset of a quadrilateral is empty, a single
listed vertex, or a complete listed side. Testing both orders gives the
ordinary face-to-face condition, also for coplanar neighbors.
-/
namespace PolyHex.Prescribed.BoundaryQuads
open Cubical Set

abbrev body (v : Fin 4 → X) := convexHull ℝ (range v)
abbrev side (v : Fin 4 → X) (j : Fin 4) := segment ℝ (v j) (v (j+1))

def Contact (v : Fin 4 → X) (A : Set X) : Prop :=
  A = ∅ ∨ (∃ i, A = {v i}) ∨ ∃ i, A = side v i

theorem contact_iff (g : Quad) {A : Set X} (cv : Convex ℝ A) :
    Contact g.v A ↔ IsExtreme ℝ g.body A ∧ ¬ g.body ⊆ A := by
  constructor
  · rintro (rfl|⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨⟨empty_subset _,fun _ _ _ _ _ hz => hz.elim⟩,fun h => (h (g.corners 0).1).elim⟩
    · refine ⟨isExtreme_singleton.mpr (g.corners i),?_⟩
      rw [← segment_same (𝕜:=ℝ)]
      exact g.not_in_segment _ _
    · exact ⟨g.sides i,g.not_in_segment _ _⟩
  · rintro ⟨ex,miss⟩
    by_cases h : ∃ x ∈ A, ∀ k, g.v k ≠ x
    · obtain ⟨x,hx,nov⟩ := h
      obtain ⟨i,eq,_⟩ := g.proper_side cv ex miss hx nov
      exact Or.inr (Or.inr ⟨i,eq⟩)
    push_neg at h
    rcases A.eq_empty_or_nonempty with e|⟨x,hx⟩
    · exact Or.inl e
    obtain ⟨i,eq⟩ := h x hx
    refine Or.inr (Or.inl ⟨i,Subset.antisymm ?_ (singleton_subset_iff.mpr (eq.symm ▸ hx))⟩)
    intro y hy
    let m := (1/2:ℝ) • x + (1/2:ℝ) • y
    have between : m ∈ openSegment ℝ x y := ⟨_,_,by norm_num,by norm_num,by norm_num,rfl⟩
    obtain ⟨k,ek⟩ := h m (cv.openSegment_subset hx hy between)
    have extreme := g.corners k
    rw [ek] at extreme
    obtain ⟨a,b⟩ := extreme.2 (ex.1 hx) (ex.1 hy) between
    exact b.trans (a.symm.trans eq.symm)

theorem segment_joins {a b c d : X} (ne : a ≠ b) (same : segment ℝ a b = segment ℝ c d) :
    TriangleSystem.Joins (a,b) c d := by
  have left := segment_endpoint a b
  have right := segment_endpoint b a
  rw [segment_symm] at right
  rw [same] at left right
  have hit {x} (h : x ∈ (segment ℝ c d).extremePoints ℝ) : x = c ∨ x = d :=
    ((mem_extremePoints_iff_forall_segment.mp h).2 c (left_mem_segment ℝ c d)
      d (right_mem_segment ℝ c d) h.1).imp Eq.symm Eq.symm
  rcases hit left with e|e <;> rcases hit right with f|f
  · exact (ne (e.trans f.symm)).elim
  · exact Or.inl (Prod.ext e f)
  · exact Or.inr (Prod.ext e f)
  · exact (ne (e.trans f.symm)).elim

theorem distinct (g : Quad) : Function.Injective (side g.v) := by
  intro i j h
  have ne := (by decide : ∀ i : Fin 4, i ≠ i+1) i
  rcases segment_joins (fun e => ne (g.inj e)) h with eq|eq
  · exact g.inj (congrArg Prod.fst eq)
  · have a : i = j+1 := g.inj (congrArg Prod.fst eq)
    have b : i+1 = j := g.inj (congrArg Prod.snd eq)
    exact ((by decide : ∀ i j : Fin 4, i = j+1 → i+1 ≠ j) i j a b).elim

#print axioms Contact
#print axioms contact_iff
#print axioms segment_joins
#print axioms distinct
end PolyHex.Prescribed.BoundaryQuads
