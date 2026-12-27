import TileTrace
import TileT0Skin
import TileT1Skin
import TileP0Skin
import TileP1Skin
import TetPassage
import TurnsReal
import Mathlib.Data.List.OfFn

/-!
# The sixteen lateral triangles of a reference frustum

Each of the four edges is directed from the even column to the odd
column. On each side of the intermediate cut, the diagonal joins the
even cap vertex to the odd cut vertex. The integer checks below use
the equation (1 + μ) M = X + μ Y before dividing by the common scale.
-/
namespace PolyHex.TileCert
noncomputable section
open Set Prescribed
open Cubical (X)
open Turns (Point)
open TetPassage (entry exit)

def columnPoint (x y : X) (mu : ℝ) : X := (1 + mu)⁻¹ • (x + mu • y)

theorem columnPoint_mem (x y : X) {mu : ℝ} (pos : 0 < mu) :
    columnPoint x y mu ∈ openSegment ℝ x y := by
  have h : 0 < 1 + mu := add_pos one_pos pos
  refine ⟨(1 + mu)⁻¹,(1 + mu)⁻¹ * mu,inv_pos.mpr h,mul_pos (inv_pos.mpr h) pos,?_,?_⟩
  · rw [← mul_one (1 + mu)⁻¹, mul_assoc, one_mul, ← mul_add, inv_mul_cancel₀ h.ne']
  · rw [columnPoint,smul_add,smul_smul]

def edgeColumns : Fin 4 → Fin 4 × Fin 4 := ![(0,1),(2,1),(2,3),(0,3)]

def sideTriple {α : Type} (z m : Fin 4 → α) (i : Fin 4) (cut : Bool) : Fin 3 → α :=
  let e := (edgeColumns i).1
  let w := (edgeColumns i).2
  if cut then ![z e,m w,m e] else ![z e,z w,m w]

def lateralHalf (z m : Fin 4 → X) : Set (Set X) :=
  ⋃ i, range (fun cut => Tri (sideTriple z m i cut))

def lateral (x y : Fin 4 → X) (mu : ℝ) : Set (Set X) :=
  let m := fun i => columnPoint (x i) (y i) mu
  lateralHalf x m ∪ lateralHalf y m

theorem mem_lateral {x y : Fin 4 → X} {mu : ℝ} {s : Set X} :
    s ∈ lateral x y mu ↔ ∃ z ∈ ({x,y} : Set (Fin 4 → X)), ∃ i cut,
      Tri (sideTriple z (fun j => columnPoint (x j) (y j) mu) i cut) = s := by
  simp [lateral,lateralHalf,mem_range,or_and_right,exists_or,eq_comm]

private theorem traces_flat {n : ℕ} (f : Fin n → List (List Point)) (k : ℤ) :
    traces (List.ofFn f).flatten k = ⋃ i, traces (f i) k := by
  ext S
  simp only [mem_traces,mem_iUnion,List.mem_flatten,List.mem_ofFn,mem_range]
  constructor
  · rintro ⟨t,⟨_,⟨i,rfl⟩,mem⟩,eq⟩
    exact ⟨i,t,mem,eq⟩
  · rintro ⟨i,t,mem,eq⟩
    exact ⟨t,⟨_,⟨i,rfl⟩,mem⟩,eq⟩

private theorem pair_traces (f : Bool → List Point) (k : ℤ) :
    traces [f false,f true] k = range (fun b => hull (f b) k) := by
  ext S
  simp [mem_traces,mem_range,or_and_right,exists_or,Bool.exists_bool,eq_comm]

private theorem hull_triple (p : Fin 3 → Point) (k : ℤ) :
    hull (List.ofFn p) k = Tri (fun j => (p j).real k) := by
  have points : {x | x ∈ List.ofFn p} = range p := Set.ext (List.mem_ofFn p)
  rw [hull,points,← range_comp]
  rfl

private def coords (p : Fin 4 → Point) (k : ℤ) : Fin 4 → X := fun i => (p i).real k

private def halfList (z m : Fin 4 → Point) : List (List Point) :=
  (List.ofFn (fun i => [List.ofFn (sideTriple z m i false),
    List.ofFn (sideTriple z m i true)])).flatten

private theorem half_traces (z m : Fin 4 → Point) (k : ℤ) :
    traces (halfList z m) k = lateralHalf (coords z k) (coords m k) := by
  rw [halfList,traces_flat,lateralHalf]
  apply iUnion_congr
  intro i
  rw [pair_traces (fun b => List.ofFn (sideTriple z m i b))]
  apply congrArg range
  funext b
  rw [hull_triple]
  apply congrArg Tri
  funext j
  cases b <;> fin_cases j <;> rfl

private def sideList (x y m : Fin 4 → Point) := halfList x m ++ halfList y m

private theorem real_add (p q : Point) (k : ℤ) :
    (Turns.add p q).real k = p.real k + q.real k := by
  funext i
  fin_cases i <;> simp [Point.real,Turns.add,add_div]

private theorem real_sub (p q : Point) (k : ℤ) :
    (Turns.sub p q).real k = p.real k - q.real k := by
  funext i
  fin_cases i <;> simp [Point.real,Turns.sub,sub_div]

private theorem real_scale (s : ℤ) (p : Point) (k : ℤ) :
    (Turns.scale s p).real k = (s : ℝ) • p.real k := by
  funext i
  fin_cases i <;> simp [Point.real,Turns.scale,mul_div_assoc]

private theorem cancel_scale (p : Point) (k s : ℤ) (hs : s ≠ 0) :
    (Turns.scale s p).real (s*k) = p.real k := by
  have nz : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  funext i
  fin_cases i <;> simp [Point.real,Turns.scale,mul_div_mul_left _ _ nz]

private def columns (x y m : Fin 4 → Point) (u : ℤ) : Prop :=
  ∀ i, Turns.scale (1+u) (m i) = Turns.add (x i) (Turns.scale u (y i))

private theorem side_traces (x y m : Fin 4 → Point) (k u : ℤ) (hu : 0 < u)
    (hm : columns x y m u) :
    traces (sideList x y m) k = lateral (coords x k) (coords y k) u := by
  have nz : 1 + (u : ℝ) ≠ 0 := (add_pos one_pos (Int.cast_pos.mpr hu)).ne'
  have eq : coords m k = fun i => columnPoint (coords x k i) (coords y k i) u := by
    funext i
    have h := congrArg (fun p : Point => p.real k) (hm i)
    simp only [real_scale,real_add,Int.cast_add,Int.cast_one] at h
    rw [columnPoint,coords,coords,coords,← h,inv_smul_smul₀ nz]
  rw [sideList,traces_append,half_traces,half_traces,eq]
  rfl

/- The three input vertices are integral in the reference tetrahedron.
The aperture formula clears all denominators with a factor of 36. -/
private def tetra : Fin 4 → Point :=
  ![⟨0,0,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩]

private theorem tetra_real (i : Fin 4) : (tetra i).real 1 = TetPassage.v i := by
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [tetra,Point.real,TetPassage.v,Frame.referenceTetra]
  rfl

private def aperturePoints (s : ℤ) (p : Fin 3 → Point) : Fin 4 → Point :=
  fun i => Turns.scale s ((Turns.aperture36 (p 0) (p 1) (p 2)).vertex i)

private theorem aperture_coords (s : ℤ) (hs : s ≠ 0) (p : Fin 3 → Point) :
    coords (aperturePoints s p) (s*36) = Aperture.corner (fun j => (p j).real 1) := by
  have div (a : Point) (i : Fin 3) : a.real 36 i = a.real 1 i / 36 := by
    fin_cases i <;> simp [Point.real]
  rw [Aperture.formula]
  funext i j
  rw [coords,aperturePoints,cancel_scale _ _ _ hs,div]
  fin_cases i <;>
    simp [Turns.aperture36,Turns.Quad.vertex,real_scale,real_add,real_sub,smul_eq_mul] <;>
    ring

private def markedIndex (b : Bool) (i : Fin 4) : Fin 3 → Fin 4 :=
  if b then ![i,0,1] else ![0,1,i]

private def marked (b : Bool) (i : Fin 4) : Fin 3 → Point := tetra ∘ markedIndex b i

private theorem tet_sides (b : Bool) (s : ℤ) (m : Fin 4 → Point) (hs : s ≠ 0)
    (hm : columns (aperturePoints s (marked b 2)) (aperturePoints s (marked b 3)) m 1) :
    traces (sideList (aperturePoints s (marked b 2)) (aperturePoints s (marked b 3)) m)
      (s*36) = lateral (Aperture.corner (entry b)) (Aperture.corner (exit b)) 1 := by
  have a : (fun i => (marked b 2 i).real 1) = entry b := by
    funext i
    rw [marked,Function.comp_apply,tetra_real]
    cases b <;> fin_cases i <;> rfl
  have d : (fun i => (marked b 3 i).real 1) = exit b := by
    funext i
    rw [marked,Function.comp_apply,tetra_real]
    cases b <;> fin_cases i <;> rfl
  rw [side_traces _ _ _ _ _ (by decide) hm,Int.cast_one,aperture_coords s hs,
    aperture_coords s hs,a,d]

theorem T0.sides_eq : traces T0.sides T0.k =
    lateral (Aperture.corner (entry false)) (Aperture.corner (exit false)) 1 :=
  tet_sides false 2 ![T0.p12,T0.p13,T0.p14,T0.p15] (by decide)
    (by intro i; fin_cases i <;> rfl)

theorem T1.sides_eq : traces T1.sides T1.k =
    lateral (Aperture.corner (entry true)) (Aperture.corner (exit true)) 1 :=
  tet_sides true 1 ![T1.p12,T1.p13,T1.p14,T1.p15] (by decide)
    (by intro i; fin_cases i <;> rfl)

private def capPoints (b : Bool) (j : Fin 5) : Fin 4 → Point :=
  fun i => Turns.scale 13 ((Turns.caps b j).vertex i)

private theorem cap_coords (b : Bool) (j : Fin 5) :
    coords (capPoints b j) (13 * (Turns.turn b).den) = Turns.layer b j :=
  funext fun _ => cancel_scale _ _ 13 (by decide)

private def multiplier (j : Fin 4) : ℤ := if j = 0 then 12 else 1

private theorem pyramid_sides (b : Bool) (m : Fin 4 → Fin 4 → Point)
    (hm : ∀ j : Fin 4, columns (capPoints b j.castSucc) (capPoints b j.succ) (m j)
      (multiplier j)) :
    traces (List.ofFn (fun j : Fin 4 =>
      sideList (capPoints b j.castSucc) (capPoints b j.succ) (m j))).flatten
      (13 * (Turns.turn b).den) =
      ⋃ j : Fin 4, lateral (Turns.layer b j.castSucc) (Turns.layer b j.succ)
        (if j = 0 then 12 else 1) := by
  rw [traces_flat]
  apply iUnion_congr
  intro j
  have pos : 0 < multiplier j := by unfold multiplier; split <;> decide
  rw [side_traces _ _ _ _ _ pos (hm j),cap_coords,cap_coords]
  simp [multiplier]

namespace P0
theorem sides_eq : traces sides k =
    ⋃ j : Fin 4, lateral (Turns.layer false j.castSucc) (Turns.layer false j.succ)
      (if j = 0 then 12 else 1) :=
  pyramid_sides false ![![p21,p22,p23,p24],![p25,p26,p27,p28],
    ![p29,p30,p31,p32],![p33,p34,p35,p36]]
    (by intro j i; fin_cases j <;> fin_cases i <;> rfl)
end P0

namespace P1
theorem sides_eq : traces sides k =
    ⋃ j : Fin 4, lateral (Turns.layer true j.castSucc) (Turns.layer true j.succ)
      (if j = 0 then 12 else 1) :=
  pyramid_sides true ![![p21,p22,p23,p24],![p25,p26,p27,p28],
    ![p29,p30,p31,p32],![p33,p34,p35,p36]]
    (by intro j i; fin_cases j <;> fin_cases i <;> rfl)
end P1

#print axioms columnPoint
#print axioms columnPoint_mem
#print axioms edgeColumns
#print axioms sideTriple
#print axioms lateralHalf
#print axioms lateral
#print axioms mem_lateral
#print axioms T0.sides_eq
#print axioms T1.sides_eq
#print axioms P0.sides_eq
#print axioms P1.sides_eq
end
end PolyHex.TileCert
