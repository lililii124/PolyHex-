import TurnsReal
import HexSupport
import Aperture

/-!
# The four bands of a reference pyramid turn

Both integer turns begin at the original square. At the other end
the same marked aperture is indexed in two cyclic orders.
-/
namespace PolyHex.Turns
noncomputable section
open Set
open Frame (referencePyramid)

def roof : Set Cubical.X := convexHull ℝ (range referencePyramid)

def base : Set Cubical.X :=
  convexHull ℝ (range (fun j : Fin 4 => referencePyramid j.castSucc))

def exitTri : Fin 3 → Cubical.X := ![referencePyramid 0,referencePyramid 1,referencePyramid 4]

def plate (b : Bool) (k : Fin 5) : Set Cubical.X := convexHull ℝ (range (layer b k))

def band (b : Bool) (k : Fin 4) : Set Cubical.X :=
  HexSupport.body (HexSupport.stack (layer b k.castSucc) (layer b k.succ))

theorem band_hull (b : Bool) (k : Fin 4) :
    band b k = convexHull ℝ (plate b k.castSucc ∪ plate b k.succ) :=
  HexSupport.stack_body _ _

theorem plate_convex (b : Bool) (k : Fin 5) : Convex ℝ (plate b k) :=
  convex_convexHull _ _

theorem roof_convex : Convex ℝ roof := convex_convexHull _ _

theorem roof_compact : IsCompact roof := (finite_range referencePyramid).isCompact_convexHull

theorem scaled_real (k : ℤ) (hk : 0 < k) (B : Quad) : (scaled k B).real k = B.real 1 := by
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have eq (p : Point) : (scale k p).real k = p.real 1 := by
    funext i
    fin_cases i <;> simp [Point.real,scale,mul_div_cancel_left₀ _ h]
  funext j
  fin_cases j <;> exact eq _

theorem layer_zero (b : Bool) :
    layer b 0 = fun j : Fin 4 => referencePyramid j.castSucc := by
  change (scaled (turn b).den X).real (turn b).den = _
  rw [scaled_real _ (den_pos b)]
  funext j i
  fin_cases j <;> fin_cases i <;> norm_num [Quad.real,Quad.vertex,Point.real,X,referencePyramid]

theorem layer_last (b : Bool) :
    layer b 4 = fun j => Aperture.corner exitTri (if b then j+1 else j) := by
  have eq : D.real 1 = Aperture.corner exitTri := by
    rw [Aperture.formula]
    funext j i
    fin_cases j <;> fin_cases i <;>
      norm_num [Quad.real,Quad.vertex,Point.real,D,exitTri,referencePyramid]
  cases b
  · change (Y straight).real 49 = _
    rw [exit_zero,scaled_real _ (by decide),eq]
    rfl
  · change (Y shifted).real 89 = _
    rw [exit_one,scaled_real _ (by decide),← eq]
    funext j
    fin_cases j <;> rfl

theorem plate_zero (b : Bool) : plate b 0 = base := by rw [plate,layer_zero,base]

theorem plate_last (b : Bool) : plate b 4 = Aperture.cap exitTri := by
  rw [plate,layer_last,Aperture.cap]
  apply congrArg (convexHull ℝ)
  ext x
  constructor
  · rintro ⟨j,rfl⟩
    exact mem_range_self _
  · rintro ⟨j,rfl⟩
    cases b
    · exact ⟨j,rfl⟩
    · exact ⟨j-1,by simp⟩

#print axioms roof
#print axioms base
#print axioms exitTri
#print axioms plate
#print axioms band
#print axioms band_hull
#print axioms plate_convex
#print axioms roof_convex
#print axioms roof_compact
#print axioms scaled_real
#print axioms layer_zero
#print axioms layer_last
#print axioms plate_zero
#print axioms plate_last

end
end PolyHex.Turns
