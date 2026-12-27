import TileSides
import Charts
import Marks

/-!
# The zero-edge predicate in physical coordinates

Changing the singular edge test by any vertex coboundary preserves
local two-colorability. One witness for a frustum prescribes the two
caps and the relative interiors of all its longitudinal segments.
-/
namespace PolyHex.Prescribed.Marking
open Set Cubical Parity Marks TileCert
local infixl:65 " ⊕₂ " => addBit
noncomputable section

variable {K : Set X} {F q : ℕ} {Q : Grid K F q} (E : Marking Q) (C : X → Bool)

def zero (x y : X) : Prop := edge E x y = C x ⊕₂ C y

theorem zero_patch {S : Set X} (cv : Convex ℝ S) (sub : S ⊆ K)
    {a : X} (ha : a ∈ S) (seed : Bool) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    zero E C x y ↔ (edge E a x ⊕₂ seed ⊕₂ C x = edge E a y ⊕₂ seed ⊕₂ C y) := by
  have h := triangle E cv sub ha hx hy
  unfold Around at h
  rw [symmetric E y a] at h
  exact (by decide : ∀ u v w t b c : Bool, u ⊕₂ v ⊕₂ w = false →
    (v = b ⊕₂ c ↔ u ⊕₂ t ⊕₂ b = w ⊕₂ t ⊕₂ c)) _ _ _ seed (C x) (C y) h

theorem zero_tet (v : Fin 4 → X) (inside : Tet v ⊆ K) :
    ∃ col : Fin 4 → Bool, ∀ i j, zero E C (v i) (v j) ↔ col i = col j := by
  have mem (j) : v j ∈ Tet v := subset_convexHull ℝ _ (mem_range_self j)
  exact ⟨fun i => edge E (v 0) (v i) ⊕₂ false ⊕₂ C (v i),
    fun i j => zero_patch E C (convex_convexHull ℝ _) inside (mem 0) false (mem i) (mem j)⟩

theorem zero_boundary (skin : ∀ x ∈ frontier K, C x = false)
    (f : Fin F) (i : Fin 4) : ¬ zero E C ((Q.quad f).v i) ((Q.quad f).v (i+1)) := by
  have h j := skin _ ((Q.skin _).mpr ⟨f,((Q.quad f).corners j).1⟩)
  rw [zero,boundary_one,h,h]
  decide

def Columns (x y : Fin 4 → X) : Prop :=
  ∃ (S : Set X) (a : X) (seed : Bool), Convex ℝ S ∧ S ⊆ K ∧ a ∈ S ∧
    (∀ j, x j ∈ S ∧ C (x j) = edge E a (x j) ⊕₂ seed ⊕₂ oddCorner j) ∧
    (∀ j, y j ∈ S ∧ C (y j) = edge E a (y j) ⊕₂ seed ⊕₂ oddCorner j) ∧
    ∀ j u, u ∈ openSegment ℝ (x j) (y j) → C u = edge E a u ⊕₂ seed ⊕₂ true

def Side (zero : X → X → Prop) (t : Fin 3 → X) : Prop :=
  ¬zero (t 0) (t 1) ∧ zero (t 1) (t 2)

namespace Columns
variable {E C} {x y : Fin 4 → X}
theorem side (h : Columns E C x y) (m : Fin 4 → X)
    (hm : ∀ j, m j ∈ openSegment ℝ (x j) (y j)) (b : Bool) (i : Fin 4) (cut : Bool) :
    Side (zero E C) (sideTriple (if b then y else x) m i cut) := by
  obtain ⟨S,a,seed,cv,sub,ha,hx,hy,mid⟩ := h
  let z := if b then y else x
  have hz : ∀ j, z j ∈ S ∧ C (z j) = edge E a (z j) ⊕₂ seed ⊕₂ oddCorner j := by
    unfold z
    split
    · exact hy
    · exact hx
  have hm' (j) : m j ∈ S :=
    cv.openSegment_subset (hx j).1 (hy j).1 (hm j)
  let l := fun u => edge E a u ⊕₂ seed ⊕₂ C u
  have zz (u v) (hu : u ∈ S) (hv : v ∈ S) :
      zero E C u v ↔ l u = l v := zero_patch E C cv sub ha seed hu hv
  have read (u t) (eq : C u = edge E a u ⊕₂ seed ⊕₂ t) : l u = t := by
    unfold l
    rw [eq]
    exact (by decide : ∀ r s : Bool, r ⊕₂ (r ⊕₂ s) = s) _ _
  have ml j := read _ _ (mid j (m j) (hm j))
  have zl j := read _ _ (hz j).2
  obtain ⟨even,odd⟩ := (by decide : ∀ j : Fin 4,
    oddCorner (edgeColumns j).1 = false ∧ oddCorner (edgeColumns j).2 = true) i
  let e := (edgeColumns i).1
  let w := (edgeColumns i).2
  cases cut
  · change ¬zero E C (z e) (z w) ∧ zero E C (z w) (m w)
    rw [zz _ _ (hz e).1 (hz w).1,zz _ _ (hz w).1 (hm' w),zl,zl,ml,even,odd]
    decide
  · change ¬zero E C (z e) (m w) ∧ zero E C (m w) (m e)
    rw [zz _ _ (hz e).1 (hm' w),zz _ _ (hm' w) (hm' e),zl,ml,ml,even]
    decide

theorem side_mu (h : Columns E C x y) (μ : Fin 4 → ℝ) (pos : ∀ j, 0 < μ j)
    (b : Bool) (i : Fin 4) (cut : Bool) :
    Side (zero E C) (sideTriple (if b then y else x)
      (fun j => columnPoint (x j) (y j) (μ j)) i cut) :=
  h.side _ (fun j => columnPoint_mem _ _ (pos j)) b i cut

end Columns
#print axioms zero
#print axioms zero_patch
#print axioms zero_tet
#print axioms zero_boundary
#print axioms Columns
#print axioms Side
#print axioms Columns.side
#print axioms Columns.side_mu
end
end PolyHex.Prescribed.Marking
