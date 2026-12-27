import TileTrace
import TileT0Skin
import TileT1Skin
import TileP0Skin
import TileP1Skin
import TetPassage
import TurnBands
import Mathlib.Data.List.OfFn

/-!
# Exterior triangles of the four reference templates

Each marked face contributes the seven triples of the aperture table.
The tetrahedra keep two other triangles and the pyramids keep three.
The shifted pyramid labels its last layer from the second aperture
corner, so the first aperture corner in that template is point 20.
-/
namespace PolyHex.TileCert
noncomputable section
open Set Prescribed
open Cubical (X)
open Turns (Point)
open Frame (referencePyramid)
open TetPassage (v entry exit)

def tetRim (b : Bool) : Set (Set X) :=
  {opposite v 0,opposite v 1} ∪ range (Aperture.ring (entry b)) ∪
    range (Aperture.ring (exit b))

def pyramidSide (i : Fin 4) : Set X :=
  Tri ![referencePyramid i.castSucc,referencePyramid (i+1).castSucc,referencePyramid 4]

def pyramidRim : Set (Set X) :=
  range (fun i : Fin 3 => pyramidSide i.succ) ∪ range (Aperture.ring Turns.exitTri)

private theorem hull_points (p : Fin 3 → Point) (k : ℤ) :
    hull (List.ofFn p) k = Tri (fun i => (p i).real k) := by
  have points : {x | x ∈ List.ofFn p} = range p := Set.ext (List.mem_ofFn p)
  rw [hull,points,← range_comp]
  rfl

private theorem trace_points {n : ℕ} (p : Fin n → Fin 3 → Point)
    (k : ℤ) (s : Fin n → Fin 3 → X) (h : ∀ i j, (p i j).real k = s i j) :
    traces (List.ofFn (fun i => List.ofFn (p i))) k = range (fun i => Tri (s i)) := by
  let f := fun i => List.ofFn (p i)
  have points : {x | x ∈ List.ofFn f} = range f := Set.ext (List.mem_ofFn f)
  rw [traces,points,← range_comp]
  apply congrArg range
  funext i
  exact (hull_points (p i) k).trans (congrArg Tri (funext (h i)))

private def ringList (t : Fin 3 → Point) (q : Fin 4 → Point) :=
  List.ofFn (fun i => List.ofFn (Aperture.triples t q i))

private theorem ring_traces (t : Fin 3 → Point) (q : Fin 4 → Point)
    (k : ℤ) (u : Fin 3 → X) (ht : ∀ i, (t i).real k = u i)
    (hq : ∀ i, (q i).real k = Aperture.corner u i) :
    traces (ringList t q) k = range (Aperture.ring u) := by
  refine trace_points (Aperture.triples t q) k (Aperture.ringPoints u) ?_
  intro i j
  unfold Aperture.ringPoints Aperture.triples
  cases Aperture.table i j with
  | inl a => exact ht a
  | inr a => exact hq a

private theorem tet_triangle (p : Fin 4 → Point) (k : ℤ)
    (hp : ∀ i, (p i).real k = v i) (a : Fin 3 → Fin 4) (i : Fin 4)
    (ha : range a = univ \ {i}) :
    hull (List.ofFn (p ∘ a)) k = opposite v i := by
  rw [hull_points,Tri,opposite,← ha,← range_comp]
  simp only [Function.comp_apply,hp]
  rfl

private theorem tet_plain (p : Fin 4 → Point) (k : ℤ) (hp : ∀ i, (p i).real k = v i) :
    traces [[p 0,p 2,p 3],[p 1,p 2,p 3]] k = {opposite v 0,opposite v 1} := by
  have zero : hull [p 1,p 2,p 3] k = opposite v 0 := by
    refine tet_triangle p k hp ![1,2,3] 0 ?_
    ext i
    simp only [mem_range,mem_diff,mem_univ,true_and,mem_singleton_iff]
    fin_cases i <;> decide
  have one : hull [p 0,p 2,p 3] k = opposite v 1 := by
    refine tet_triangle p k hp ![0,2,3] 1 ?_
    ext i
    simp only [mem_range,mem_diff,mem_univ,true_and,mem_singleton_iff]
    fin_cases i <;> decide
  ext s
  simp [mem_traces,or_and_right,exists_or,zero,one,eq_comm,or_comm]

private theorem tet_traces (b : Bool) (p d e : Fin 4 → Point) (k : ℤ)
    (hp : ∀ i, (p i).real k = v i)
    (hd : ∀ i, (d i).real k = Aperture.corner (entry b) i)
    (he : ∀ i, (e i).real k = Aperture.corner (exit b) i) :
    traces ([[p 0,p 2,p 3],[p 1,p 2,p 3]] ++
      ringList (if b then ![p 2,p 0,p 1] else ![p 0,p 1,p 2]) d ++
      ringList (if b then ![p 3,p 0,p 1] else ![p 0,p 1,p 3]) e) k = tetRim b := by
  rw [traces_append,traces_append,tet_plain p k hp,
    ring_traces _ d k (entry b) ?_ hd,ring_traces _ e k (exit b) ?_ he,tetRim]
  all_goals
    intro i
    cases b <;> fin_cases i <;> exact hp _

private theorem pyramid_traces (p : Fin 5 → Point) (q : Fin 4 → Point) (k : ℤ)
    (hp : ∀ i, (p i).real k = referencePyramid i)
    (hq : ∀ i, (q i).real k = Aperture.corner Turns.exitTri i) :
    traces (List.ofFn (fun i : Fin 3 =>
      List.ofFn ![p i.succ.castSucc,p (i.succ+1).castSucc,p 4]) ++
      ringList ![p 0,p 1,p 4] q) k = pyramidRim := by
  rw [traces_append,ring_traces _ q k Turns.exitTri ?_ hq,pyramidRim]
  · apply congrArg (fun S => S ∪ range (Aperture.ring Turns.exitTri))
    refine trace_points (fun i : Fin 3 => ![p i.succ.castSucc,p (i.succ+1).castSucc,p 4])
      k (fun i => ![referencePyramid i.succ.castSucc,referencePyramid (i.succ+1).castSucc,
        referencePyramid 4]) ?_
    intro i j
    fin_cases j <;> exact hp _
  · intro i
    fin_cases i <;> exact hp _

private theorem tet_other (b : Bool) {i : Fin 4} (h3 : i ≠ 3) (h2 : i ≠ 2) :
    opposite v i ∈ tetRim b := by
  have cases' : i = 0 ∨ i = 1 := by omega
  exact Or.inl (Or.inl (cases'.imp (congrArg (opposite v)) (congrArg (opposite v))))

private theorem pyramid_other {i : Fin 4} (h : i ≠ 0) : pyramidSide i ∈ pyramidRim := by
  obtain ⟨j,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h
  exact Or.inl (mem_range_self j)

namespace T0
theorem rim_eq : traces rim k = tetRim false := by
  refine tet_traces false ![p0,p1,p2,p3] ![p4,p5,p6,p7] ![p8,p9,p10,p11] k ?_ ?_ ?_
  all_goals
    intro i
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,k,Point.real,
        Aperture.corner,StellarMap.evaluate_apply,Fin.sum_univ_three,Aperture.coeff,
        entry,exit,v,Frame.referenceTetra]

theorem entry_ring (i : Fin 7) : Aperture.ring (entry false) i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (Or.inl (Or.inr (mem_range_self i)))

theorem exit_ring (i : Fin 7) : Aperture.ring (exit false) i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (Or.inr (mem_range_self i))

theorem untouched {i : Fin 4} (h3 : i ≠ 3) (h2 : i ≠ 2) :
    opposite v i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (tet_other false h3 h2)

#print axioms rim_eq
#print axioms entry_ring
#print axioms exit_ring
#print axioms untouched
end T0

namespace T1
theorem rim_eq : traces rim k = tetRim true := by
  refine tet_traces true ![p0,p1,p2,p3] ![p4,p5,p6,p7] ![p8,p9,p10,p11] k ?_ ?_ ?_
  all_goals
    intro i
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,k,Point.real,
        Aperture.corner,StellarMap.evaluate_apply,Fin.sum_univ_three,Aperture.coeff,
        entry,exit,v,Frame.referenceTetra] <;> rfl

theorem entry_ring (i : Fin 7) : Aperture.ring (entry true) i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (Or.inl (Or.inr (mem_range_self i)))

theorem exit_ring (i : Fin 7) : Aperture.ring (exit true) i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (Or.inr (mem_range_self i))

theorem untouched {i : Fin 4} (h3 : i ≠ 3) (h2 : i ≠ 2) :
    opposite v i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (tet_other true h3 h2)

#print axioms rim_eq
#print axioms entry_ring
#print axioms exit_ring
#print axioms untouched
end T1

namespace P0
theorem rim_eq : traces rim k = pyramidRim := by
  refine pyramid_traces ![p0,p1,p2,p3,p4] ![p17,p18,p19,p20] k ?_ ?_
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p0,p1,p2,p3,p4,k,Point.real,referencePyramid]
  · intro i
    rw [Aperture.formula]
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p17,p18,p19,p20,k,Point.real,Turns.exitTri,referencePyramid]

theorem exit_ring (i : Fin 7) : Aperture.ring Turns.exitTri i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (Or.inr (mem_range_self i))

theorem untouched {i : Fin 4} (h : i ≠ 0) : pyramidSide i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (pyramid_other h)

#print axioms rim_eq
#print axioms exit_ring
#print axioms untouched
end P0

namespace P1
theorem rim_eq : traces rim k = pyramidRim := by
  refine pyramid_traces ![p0,p1,p2,p3,p4] ![p20,p17,p18,p19] k ?_ ?_
  · intro i
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p0,p1,p2,p3,p4,k,Point.real,referencePyramid]
  · intro i
    rw [Aperture.formula]
    funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [p17,p18,p19,p20,k,Point.real,Turns.exitTri,referencePyramid]

theorem exit_ring (i : Fin 7) : Aperture.ring Turns.exitTri i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (Or.inr (mem_range_self i))

theorem untouched {i : Fin 4} (h : i ≠ 0) : pyramidSide i ∈ traces skin k := by
  rw [skin,traces_append,rim_eq]
  exact Or.inl (pyramid_other h)

#print axioms rim_eq
#print axioms exit_ring
#print axioms untouched
end P1

#print axioms tetRim
#print axioms pyramidSide
#print axioms pyramidRim
end
end PolyHex.TileCert
