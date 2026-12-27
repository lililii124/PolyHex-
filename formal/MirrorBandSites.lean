import MirrorBandGrid
import HalfFacets
import PyramidFaces

/-!
# Incidence of the upper triangles with the upper cap

The eight sites of the half band are extreme in the closed half band.
For any two different patches their common sites therefore generate
their entire geometric intersection.
-/
namespace PolyHex.MirrorBand
open Set Cubical Prescribed
noncomputable section

abbrev Site := Bool × Fin 4
abbrev Tile := Fin 4 × Bool
abbrev Cell := Option Tile

def source (k : Tile) : Site := (true,even k.1)
def first (k : Tile) : Site := (!k.2,odd k.1)
def last (k : Tile) : Site := (false,if k.2 then even k.1 else odd k.1)

def nodes : Cell → List Site
  | none => [(true,0),(true,1),(true,2),(true,3)]
  | some k => [source k,first k,last k]

def names (r : Cell) : Set Site := {p | p ∈ nodes r}

def index (p : Site) : Corner := CubeExample.cycle (if p.1 then 5 else 4) p.2

theorem index_inj : Function.Injective index :=
  fun i j => (by decide : ∀ i j, index i = index j → i = j) i j

namespace Model
variable (D : Model)

def point (p : Site) : X := if p.1 then D.hi p.2 else mid p.2

theorem point_index (p : Site) : D.point p = D.vertex false (index p) := by
  obtain ⟨a,i⟩ := p
  cases a <;> fin_cases i <;> rfl

theorem point_inj : Function.Injective D.point := by
  intro i j e
  rw [D.point_index,D.point_index] at e
  exact index_inj ((D.planes false).inj e)

theorem point_extreme (p : Site) :
    D.point p ∈ D.halfBand.cell.body.extremePoints ℝ := by
  rw [D.point_index]
  exact (D.planes false).extreme_vertex (index p)

theorem triple_sites (k : Tile) :
    D.triple k = ![D.point (source k),D.point (first k),D.point (last k)] := by
  obtain ⟨i,b⟩ := k
  cases b <;> rfl

theorem triple_independent (k : Tile) : AffineIndependent ℝ (D.triple k) := by
  obtain ⟨i,b⟩ := k
  cases b
  · have perm : ∀ i, let t := if i = 0 ∨ i = 3 then (![3,2,1] : Fin 3 → Fin 4)
        else ![2,3,0]
      D.triple (i,false) = ![(D.panel i).v (t 0),(D.panel i).v (t 1),(D.panel i).v (t 2)] := by
      intro j
      rw [panel_vertex]
      by_cases h : j = 0 ∨ j = 3
      · simp only [if_pos h]; rfl
      · simp only [if_neg h]; rfl
    rw [perm i]
    by_cases h : i = 0 ∨ i = 3
    · simp only [if_pos h]
      apply Quad.three <;> decide
    · simp only [if_neg h]
      apply Quad.three <;> decide
  · have perm : ∀ i, let t := if i = 0 ∨ i = 3 then (![3,1,0] : Fin 3 → Fin 4)
        else ![2,0,1]
      D.triple (i,true) = ![(D.panel i).v (t 0),(D.panel i).v (t 1),(D.panel i).v (t 2)] := by
      intro j
      rw [panel_vertex]
      by_cases h : j = 0 ∨ j = 3
      · simp only [if_pos h]; rfl
      · simp only [if_neg h]; rfl
    rw [perm i]
    by_cases h : i = 0 ∨ i = 3
    · simp only [if_pos h]
      apply Quad.three <;> decide
    · simp only [if_neg h]
      apply Quad.three <;> decide

def patch : Cell → Set X
  | none => D.cap.body
  | some k => D.triangle k

theorem patch_cover : (⋃ r, D.patch r) = Reflection.flat '' Reflection.surface D.supports := by
  rw [D.surface_triangles]
  ext x
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro ⟨_|k,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,h⟩
  · rintro (h|⟨k,h⟩)
    · exact ⟨none,h⟩
    · exact ⟨some k,h⟩

theorem patch_sub (r : Cell) : D.patch r ⊆ D.halfBand.cell.body := by
  cases r with
  | none => exact D.halfBand.face_sub 5
  | some k => exact (D.triangle_sub k).trans (D.halfBand.face_sub _)

theorem patch_hull (r : Cell) : D.patch r = convexHull ℝ (D.point '' names r) := by
  cases r with
  | none =>
    rw [patch,D.cap_body]
    apply congrArg (convexHull ℝ)
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨(true,i),(by decide : ∀ i, (true,i) ∈ nodes none) i,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      have h : p.1 = true := (by decide : ∀ p ∈ nodes none, p.1 = true) p hp
      exact ⟨p.2,by simp [point,h]⟩
  | some k =>
    rw [patch,triangle,Tri,D.triple_sites]
    apply congrArg (convexHull ℝ)
    have e : names (some k) = {source k,first k,last k} := by
      ext p
      simp [names,nodes]
    rw [e,image_insert_eq,image_pair]
    ext x
    simp only [mem_range,Fin.exists_fin_succ,IsEmpty.exists_iff,or_false,mem_insert_iff,
      mem_singleton_iff,Matrix.cons_val_zero,Matrix.cons_val_succ,eq_comm]

theorem point_in_patch (r : Cell) (p : Site) : D.point p ∈ D.patch r ↔ p ∈ names r := by
  constructor
  · intro h
    have e := inter_extremePoints_subset_extremePoints_of_subset (D.patch_sub r)
      ⟨h,D.point_extreme p⟩
    rw [D.patch_hull] at e
    obtain ⟨q,hq,eq⟩ := extremePoints_convexHull_subset e
    exact D.point_inj eq ▸ hq
  · intro h
    rw [D.patch_hull]
    exact subset_convexHull ℝ _ (mem_image_of_mem _ h)

theorem patch_convex (r) : Convex ℝ (D.patch r) := by
  rw [D.patch_hull]
  exact convex_convexHull _ _

private theorem clip (k : Tile) (r : Cell) :
    IsExtreme ℝ (D.patch (some k)) (D.patch (some k) ∩ D.patch r) := by
  cases r with
  | none =>
    have f := (D.halfBand.facet 5).1.2.2.2
    refine ⟨inter_subset_left,?_⟩
    intro x hx y hy z hz seg
    obtain ⟨a,b⟩ := f.2 (D.patch_sub _ hx) (D.patch_sub _ hy) hz.2 seg
    exact ⟨⟨hx,a⟩,hy,b⟩
  | some l => exact D.triangle_contact k l

private theorem hull_clip (k : Tile) (r : Cell) :
    D.patch (some k) ∩ D.patch r =
      convexHull ℝ (D.point '' (names (some k) ∩ names r)) := by
  have cv := (D.patch_convex (some k)).inter (D.patch_convex r)
  have e := D.clip k r
  rw [D.patch_hull (some k)] at cv e ⊢
  rw [PyramidFaces.generated_by_vertices cv e]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,_,h⟩
    exact ⟨p,⟨hp,(D.point_in_patch _ _).mp h⟩,rfl⟩
  · rintro ⟨p,⟨hp,h⟩,rfl⟩
    exact ⟨mem_image_of_mem _ hp,subset_convexHull ℝ _ (mem_image_of_mem _ hp),
      (D.point_in_patch _ _).mpr h⟩

theorem patch_inter (r s : Cell) :
    D.patch r ∩ D.patch s = convexHull ℝ (D.point '' (names r ∩ names s)) := by
  cases r with
  | none =>
    cases s with
    | none => rw [inter_self,inter_self,D.patch_hull]
    | some k => rw [inter_comm,inter_comm (names _),D.hull_clip]
  | some k => exact D.hull_clip _ _

#print axioms point_index
#print axioms point_inj
#print axioms point_extreme
#print axioms triple_sites
#print axioms triple_independent
#print axioms patch_cover
#print axioms patch_sub
#print axioms patch_hull
#print axioms point_in_patch
#print axioms patch_convex
#print axioms patch_inter
end Model
#print axioms index_inj
end
end PolyHex.MirrorBand
