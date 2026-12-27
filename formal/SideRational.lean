import SideSolid
import RationalHeight

/-!
# Rationality of all reflection layer vertices

The only coordinates used beyond the input corners are the center
height and rational constants. The support equations certify the
geometry and do not enter the vertex formulas.
-/
namespace PolyHex.Reflection
open Set Cubical Prescribed Rational
noncomputable section

theorem flat_rational_iff (v : Point) :
    RationalPoint (flat v) ↔ Coords v.1 ∧ Scalar v.2 := by
  constructor
  · intro h
    refine ⟨?_,h 2⟩
    intro j
    fin_cases j
    · exact h 0
    · exact h 1
  · rintro ⟨hx,hz⟩ j
    fin_cases j
    · exact hx 0
    · exact hx 1
    · exact hz

theorem mirror_rational {v : Point} (h : RationalPoint (flat v)) :
    RationalPoint (flat (mirror v)) := by
  obtain ⟨hx,hz⟩ := (flat_rational_iff v).mp h
  refine (flat_rational_iff _).mpr ⟨hx,?_⟩
  change Scalar (-v.2)
  simpa only [zero_sub] using Scalar.zero.sub hz

theorem flatFlip_rational {x : X} (h : RationalPoint x) : RationalPoint (flatFlip x) := by
  have hx : RationalPoint (flat (flat.symm x)) := by rwa [flat.apply_symm_apply]
  have ht := mirror_rational hx
  rwa [← flatFlip_apply,flat.apply_symm_apply] at ht

variable {ι : Type*} (P : Supports ι)

theorem q_rational (eta : Scalar P.η) {v : Point} (h : RationalPoint (flat v)) :
    RationalPoint (flat (q P v)) := by
  obtain ⟨hx,hz⟩ := (flat_rational_iff v).mp h
  have half : Scalar (1/2) := ⟨1/2,by norm_num⟩
  have two : Scalar 2 := ⟨2,by norm_num⟩
  rw [(q_eq P v).1]
  exact (flat_rational_iff _).mpr ⟨fun j => half.mul (hx j),(hz.add eta).div two⟩

theorem r_rational (eta : Scalar P.η) {v : Point} (h : RationalPoint (flat v)) :
    RationalPoint (flat (r P v,0)) := by
  obtain ⟨hx,hz⟩ := (flat_rational_iff v).mp h
  have three : Scalar 3 := ⟨3,by norm_num⟩
  have scale : Scalar (k₀ P v) := eta.div ((three.mul eta).add hz)
  exact (flat_rational_iff _).mpr ⟨fun j => scale.mul (hx j),Scalar.zero⟩

private theorem stack_rational {x y : Fin 4 → X}
    (hx : ∀ j, RationalPoint (x j)) (hy : ∀ j, RationalPoint (y j)) (u : Corner) :
    RationalPoint (HexSupport.stack x y u) := by
  unfold HexSupport.stack
  split
  · exact hy _
  · exact hx _

variable (g : Quad) (i : ι)
  (face : ∀ v ∈ flat.symm '' g.body, P.n i v.1 + P.a i * v.2 = P.c i)
  (up : ∀ v ∈ flat.symm '' g.body, 0 ≤ v.2)

theorem solidA_ordered_corner (u : Corner) :
    (solidA P g i face).cell.corner u =
      HexSupport.stack g.v (fun j => flat (q P (flat.symm (g.v j)))) u := by
  have eq : (solidA P g i face).cell.corner u =
      HexSupport.stack ((solidA P g i face).face 4).v ((solidA P g i face).face 5).v u := by
    rw [solidA,Radial.solid_corner,Radial.solid_bottom_order,Radial.solid_top_order]
  rw [eq,solidA_lower,funext (solidA_upper P g i face)]

theorem solidB_ordered_corner (u : Corner) :
    (solidB P g i face up).cell.corner u =
      HexSupport.stack (fun j => flat (q P (flat.symm (g.v j))))
        (fun j => flat (r P (flat.symm (g.v j)),0)) u := by
  have eq : (solidB P g i face up).cell.corner u =
      HexSupport.stack ((solidB P g i face up).face 4).v ((solidB P g i face up).face 5).v u := by
    rw [solidB,Radial.solid_corner,Radial.solid_bottom_order,Radial.solid_top_order]
  rw [eq,solidB_lower,funext (solidA_upper P g i face),funext (solidB_upper P g i face up)]

section
variable (eta : Scalar P.η) (rat : ∀ j, RationalPoint (g.v j))
include eta rat

theorem layerSolid_rational (b : Bool) (u : Corner) :
    RationalPoint ((layerSolid P g i face up b).cell.corner u) := by
  have input (j : Fin 4) : RationalPoint (flat (flat.symm (g.v j))) := by
    rw [flat.apply_symm_apply]
    exact rat j
  have mid (j : Fin 4) := q_rational P eta (input j)
  cases b
  · change RationalPoint ((solidA P g i face).cell.corner u)
    rw [solidA_ordered_corner]
    exact stack_rational rat mid u
  · change RationalPoint ((solidB P g i face up).cell.corner u)
    rw [solidB_ordered_corner]
    exact stack_rational mid (fun j => r_rational P eta (input j)) u

theorem sideSolid_rational (m b : Bool) (u : Corner) :
    RationalPoint ((sideSolid P g i face up m b).cell.corner u) := by
  cases m
  · exact layerSolid_rational P g i face up eta rat b u
  · change RationalPoint (((layerSolid P g i face up b).linear flatFlip).cell.corner u)
    rw [SolidHex.linear_corner]
    exact flatFlip_rational (layerSolid_rational P g i face up eta rat b u)

theorem sideSolid_vertex_rational (m b : Bool) (f : Fin 6) (j : Fin 4) :
    RationalPoint (((sideSolid P g i face up m b).face f).v j) := by
  let C := sideSolid P g i face up m b
  have hx := (C.facet f).1.2.2.2.extremePoints_subset_extremePoints ((C.face f).corners j)
  rw [C.cell.vertices] at hx
  obtain ⟨u,hu⟩ := hx
  change RationalPoint ((C.face f).v j)
  rw [← hu]
  exact sideSolid_rational P g i face up eta rat m b u

include face up in
theorem sideLayer_rational (m b : Bool) {x : X}
    (hx : x ∈ (flat '' sideLayer P m b (flat.symm '' g.body)).extremePoints ℝ) :
    RationalPoint x := by
  rw [← sideSolid_body P g i face up m b,HexCell.vertices] at hx
  obtain ⟨u,rfl⟩ := hx
  exact sideSolid_rational P g i face up eta rat m b u

end

theorem sideSolid_rationalize (rat : ∀ j, RationalPoint (g.v j)) (m b : Bool) (u : Corner) :
    RationalPoint ((sideSolid P.rationalize g i face up m b).cell.corner u) :=
  sideSolid_rational P.rationalize g i face up P.rationalize_eta rat m b u

#print axioms flat_rational_iff
#print axioms mirror_rational
#print axioms flatFlip_rational
#print axioms q_rational
#print axioms r_rational
#print axioms solidA_ordered_corner
#print axioms solidB_ordered_corner
#print axioms layerSolid_rational
#print axioms sideSolid_rational
#print axioms sideSolid_vertex_rational
#print axioms sideLayer_rational
#print axioms sideSolid_rationalize

end
end PolyHex.Reflection
