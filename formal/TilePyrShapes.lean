import TileP0Data
import TileP1Data
import TileSeal
import TurnBands
import Mathlib.Data.List.OfFn

/-!
# Pyramid certificate coordinates

Both lists of band vertices use thirteen times the denominator of their
turn. Cancelling the common factor identifies each layer with its plate.
The concrete lists are then checked by reduction, including the cyclic
order of the last layer of the shifted turn.
-/
namespace PolyHex.TileCert
open Set
open Turns (Point)

private theorem scaled_hull {n : ℕ} (f : Fin n → Point) (d s : ℤ) (hs : s ≠ 0) :
    hull (List.ofFn (fun i => Turns.scale s (f i))) (s * d) =
      convexHull ℝ (range (fun i => (f i).real d)) := by
  have points (g : Fin n → Point) : {p | p ∈ List.ofFn g} = range g :=
    Set.ext (List.mem_ofFn g)
  have nz : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [hull,points,← range_comp]
  apply congrArg (convexHull ℝ)
  apply congrArg Set.range
  funext i j
  fin_cases j <;> simp [Point.real,Turns.scale,mul_div_mul_left _ _ nz]

private def pyramid : Fin 5 → Point :=
  ![Turns.X.a,Turns.X.b,Turns.X.c,Turns.X.d,⟨0,0,72⟩]

private theorem pyramid_hull (s : ℤ) (hs : s ≠ 0) :
    hull (List.ofFn (fun i => Turns.scale s (pyramid i))) s = Turns.roof := by
  have eq : (fun i => (pyramid i).real 1) = Frame.referencePyramid := by
    funext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pyramid,Turns.X,Point.real,Frame.referencePyramid]
  simpa only [mul_one,eq,Turns.roof] using scaled_hull pyramid 1 s hs

private theorem hull_append (p q : List Point) (k : ℤ) :
    hull (p ++ q) k = convexHull ℝ (hull p k ∪ hull q k) := by
  have points : {x | x ∈ p ++ q} = {x | x ∈ p} ∪ {x | x ∈ q} :=
    Set.ext (fun _ => List.mem_append)
  unfold hull
  rw [points,image_union,convexHull_convexHull_union_left,convexHull_convexHull_union_right]

private def layerPoints (b : Bool) (j : Fin 5) : List Point :=
  List.ofFn (fun i => Turns.scale 13 ((Turns.caps b j).vertex i))

private theorem layer_hull (b : Bool) (j : Fin 5) :
    hull (layerPoints b j) (13 * (Turns.turn b).den) = Turns.plate b j :=
  scaled_hull (Turns.caps b j).vertex (Turns.turn b).den 13 (by decide)

private def bandPoints (b : Bool) (i : Fin 4) : List Point :=
  layerPoints b i.castSucc ++ layerPoints b i.succ

private theorem band_hull (b : Bool) (i : Fin 4) :
    hull (bandPoints b i) (13 * (Turns.turn b).den) = Turns.band b i := by
  rw [bandPoints,hull_append,layer_hull,layer_hull,Turns.band_hull]

private theorem all_bands (b : Bool) :
    hull (bandPoints b 0) (13 * (Turns.turn b).den) ∪
    hull (bandPoints b 1) (13 * (Turns.turn b).den) ∪
    hull (bandPoints b 2) (13 * (Turns.turn b).den) ∪
    hull (bandPoints b 3) (13 * (Turns.turn b).den) = ⋃ i, Turns.band b i := by
  simp only [band_hull]
  ext x
  simp only [mem_union,mem_iUnion]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

namespace P0
theorem parent_eq : hull parent k = Turns.roof := pyramid_hull k (by decide)

theorem band_eq : hull band0 k ∪ hull band1 k ∪ hull band2 k ∪ hull band3 k =
    ⋃ i, Turns.band false i := all_bands false

theorem band_one (j : Fin 4) :
    hull (![band0,band1,band2,band3] j) k = Turns.band false j := by
  have eq : ![band0,band1,band2,band3] j = bandPoints false j := by fin_cases j <;> rfl
  rw [eq]
  exact band_hull false j

#print axioms band_one

#print axioms parent_eq
#print axioms band_eq
end P0

namespace P1
theorem parent_eq : hull parent k = Turns.roof := pyramid_hull k (by decide)

theorem band_eq : hull band0 k ∪ hull band1 k ∪ hull band2 k ∪ hull band3 k =
    ⋃ i, Turns.band true i := all_bands true

theorem band_one (j : Fin 4) :
    hull (![band0,band1,band2,band3] j) k = Turns.band true j := by
  have eq : ![band0,band1,band2,band3] j = bandPoints true j := by fin_cases j <;> rfl
  rw [eq]
  exact band_hull true j

#print axioms band_one

#print axioms parent_eq
#print axioms band_eq
end P1
end PolyHex.TileCert
