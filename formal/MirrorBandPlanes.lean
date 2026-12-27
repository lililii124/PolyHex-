import MirrorBandHull
import SideSolid

/-!
# The five upper panels as actual facets

The six cuts at the square sides and the two graphs certify both
the full band and its upper half. The lower face of the upper half
lies in the mirror and is omitted from the upper surface.
-/
namespace PolyHex.MirrorBand
open Set Cubical Reflection Prescribed
open HexSupport (On Planes)
noncomputable section

/-- The four side indices in cyclic order, starting at the bottom edge
of the base square. Each edge is oriented from even to odd. -/
def side (i : Fin 4) : Fin 6 := ![2,1,3,0] i
def even (i : Fin 4) : Fin 4 := ![0,2,2,0] i
def odd (i : Fin 4) : Fin 4 := ![1,1,3,3] i

theorem side_inj : Function.Injective side :=
  fun i j => (by decide : ∀ i j, side i = side j → i = j) i j

theorem side_ne_top : ∀ i, side i ≠ 5 := by decide
theorem side_ne_zero : ∀ i, side i ≠ 4 := by decide

theorem flip_mid (i : Fin 4) : flatFlip (mid i) = mid i := by
  change flat (mirror (flat.symm (mid i))) = _
  rw [mid,flat.symm_apply_apply]
  simp only [mirror,neg_zero]

namespace Model
variable (D : Model)

theorem flip_hi (i : Fin 4) : flatFlip (D.hi i) = D.lo i := by
  change flat (mirror (flat.symm (D.hi i))) = _
  rw [hi,flat.symm_apply_apply]
  rfl

theorem mid_mean (i : Fin 4) : (1/2 : ℝ) • D.hi i + (1/2 : ℝ) • D.lo i = mid i := by
  rw [hi,lo,mid,← map_smul,← map_smul,← map_add]
  apply congrArg flat
  apply Prod.ext
  · change (1/2 : ℝ) • base i + (1/2 : ℝ) • base i = _
    rw [← add_smul,show (1/2 : ℝ) + 1/2 = 1 from by norm_num,one_smul]
  · change (1/2 : ℝ) * D.height (base i) + 1/2 * -D.height (base i) = 0
    ring

def cuts (full : Bool) : Fin 6 → (X →ₗ[ℝ] ℝ) :=
  let tilt : X →ₗ[ℝ] ℝ := D.a • LinearMap.proj 0 + D.b • LinearMap.proj 1
  ![LinearMap.proj 0,-LinearMap.proj 0,LinearMap.proj 1,-LinearMap.proj 1,
    if full then tilt + LinearMap.proj 2 else LinearMap.proj 2,tilt - LinearMap.proj 2]

def level (full : Bool) : Fin 6 → ℝ := ![-1,-1,-1,-1,if full then -D.c else 0,-D.c]

private theorem test (full : Bool) (f : Fin 6) (u : Corner) :
    (On f u → D.cuts full f (D.vertex full u) = D.level full f) ∧
    (¬ On f u → D.level full f < D.cuts full f (D.vertex full u)) := by
  obtain ⟨i,j,k⟩ := u
  have pos := D.positive i j
  fin_cases f
  · change (i = false → sign i = -1) ∧ (¬ i = false → -1 < sign i)
    cases i <;> norm_num [sign]
  · change (i = true → -sign i = -1) ∧ (¬ i = true → -1 < -sign i)
    cases i <;> norm_num [sign]
  · change (j = false → sign j = -1) ∧ (¬ j = false → -1 < sign j)
    cases j <;> norm_num [sign]
  · change (j = true → -sign j = -1) ∧ (¬ j = true → -1 < -sign j)
    cases j <;> norm_num [sign]
  · cases full
    · change (k = false → (if k then D.height (xy i j) else 0) = 0) ∧
        (¬ k = false → 0 < (if k then D.height (xy i j) else 0))
      cases k <;> simp [D.height_pos (xy_mem i j)]
    · let t := if k then D.height (xy i j) else -D.height (xy i j)
      change (k = false → D.a * sign i + D.b * sign j + t = -D.c) ∧
        (¬ k = false → -D.c < D.a * sign i + D.b * sign j + t)
      cases k <;> simp [t,height,xy] <;> linarith
  · let t := if k then D.height (xy i j) else D.bottom full (xy i j)
    change (k = true → D.a * sign i + D.b * sign j - t = -D.c) ∧
      (¬ k = true → -D.c < D.a * sign i + D.b * sign j - t)
    cases k <;> cases full <;> simp [t,height,xy,bottom] <;> linarith

def planes (full : Bool) : Planes (D.vertex full) where
  cut := D.cuts full
  rhs := D.level full
  eq f u := (D.test full f u).1
  pos f u := (D.test full f u).2

def band : SolidHex := (D.planes true).certified
def halfBand : SolidHex := (D.planes false).certified
def cap : Quad := D.halfBand.face 5
def panel (i : Fin 4) : Quad := D.halfBand.face (side i)

theorem band_body : D.band.cell.body = flat '' solid D.supports := (D.region_hull true).symm
theorem half_body : D.halfBand.cell.body = flat '' upper D.supports := (D.region_hull false).symm

theorem cap_vertex (i : Fin 4) : D.cap.v i = D.hi i := by fin_cases i <;> rfl
theorem cap_body : D.cap.body = convexHull ℝ (range D.hi) := by
  rw [Quad.body,funext D.cap_vertex]

theorem panel_vertex (i : Fin 4) :
    (D.panel i).v =
    if i = 0 ∨ i = 3 then ![mid (even i),mid (odd i),D.hi (odd i),D.hi (even i)]
    else ![mid (odd i),mid (even i),D.hi (even i),D.hi (odd i)] := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

theorem tight (v : Point) (i : Fin 5) :
    D.supports.n i v.1 + D.supports.a i * v.2 = D.supports.c i ↔
      D.cuts false (![0,1,2,3,5] i) (flat v) = D.level false (![0,1,2,3,5] i) := by
  fin_cases i
  · change -v.1 0 + 0 * v.2 = 1 ↔ v.1 0 = -1
    constructor <;> intro h <;> linarith
  · change v.1 0 + 0 * v.2 = 1 ↔ -v.1 0 = -1
    simp
  · change -v.1 1 + 0 * v.2 = 1 ↔ v.1 1 = -1
    constructor <;> intro h <;> linarith
  · change v.1 1 + 0 * v.2 = 1 ↔ -v.1 1 = -1
    simp
  · change -(D.a * v.1 0 + D.b * v.1 1) + 1 * v.2 = D.c ↔
      D.a * v.1 0 + D.b * v.1 1 - v.2 = -D.c
    constructor <;> intro h <;> linarith

theorem surface_eq : flat '' surface D.supports = D.cap.body ∪ ⋃ i, (D.panel i).body := by
  have face (f : Fin 6) : (D.halfBand.face f).body =
      flat '' upper D.supports ∩ {x | D.cuts false f x = D.level false f} := by
    rw [← D.half_body]
    exact (D.planes false).side_eq f
  have slot : ∀ i : Fin 5, (![0,1,2,3,5] i : Fin 6) = 5 ∨
      ∃ j, (![0,1,2,3,5] i : Fin 6) = side j := by decide
  have onto : ∀ j, ∃ i : Fin 5, (![0,1,2,3,5] i : Fin 6) = side j := by decide
  apply Subset.antisymm
  · rintro _ ⟨v,⟨up,i,h⟩,rfl⟩
    have mem := (D.tight v i).mp h
    rcases slot i with e|⟨j,e⟩
    · rw [e] at mem
      exact Or.inl ((face 5).symm ▸ ⟨mem_image_of_mem flat up,mem⟩)
    · rw [e] at mem
      exact Or.inr (mem_iUnion.mpr ⟨j,(face _).symm ▸ ⟨mem_image_of_mem flat up,mem⟩⟩)
  · have sub (i : Fin 5) :
        (D.halfBand.face (![0,1,2,3,5] i)).body ⊆ flat '' surface D.supports := by
      rw [face]
      rintro _ ⟨⟨v,hv,rfl⟩,h⟩
      exact ⟨v,⟨hv,i,(D.tight v i).mpr h⟩,rfl⟩
    apply union_subset (sub 4)
    apply iUnion_subset
    intro j
    obtain ⟨i,h⟩ := onto j
    have g := sub i
    rw [h] at g
    exact g

#print axioms flip_hi
#print axioms mid_mean
#print axioms cuts
#print axioms level
#print axioms planes
#print axioms band
#print axioms halfBand
#print axioms cap
#print axioms panel
#print axioms band_body
#print axioms half_body
#print axioms cap_vertex
#print axioms cap_body
#print axioms panel_vertex
#print axioms tight
#print axioms surface_eq
end Model
#print axioms side
#print axioms even
#print axioms odd
#print axioms side_inj
#print axioms side_ne_top
#print axioms side_ne_zero
#print axioms flip_mid
end
end PolyHex.MirrorBand
