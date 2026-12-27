import TrianglePlanes
import FoldPlanes
import HexCertificate

/-!
# A supporting-line test for the prescribed quadrilateral

The four points lie in a common plane. For each consecutive pair, the
two remaining points lie strictly on the same side of its line in that
plane. This criterion uses no diagonal data or extremality certificates.
To recover a quadrilateral from it, extrude in a transverse direction and
apply the six-plane theorem to the prism.
-/
namespace PolyHex.Prescribed
open Set Cubical HexSupport

def StrictPlanar (v : Fin 4 → X) : Prop :=
  (∃ n : X →ₗ[ℝ] ℝ, n ≠ 0 ∧ ∀ i, n (v i) = n (v 0)) ∧
    ∀ i, ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ),
      L (v i) = d ∧ L (v (i+1)) = d ∧
      ∀ j, j ≠ i → j ≠ i+1 → d < L (v j)

private theorem transfer_pos {L : X →ₗ[ℝ] ℝ} {d : ℝ} {a b c : X}
    (eq : L a = d) (h : c ∈ openSegment ℝ a b) : d < L c ↔ d < L b := by
  obtain ⟨u,v,_,hv,s,rfl⟩ := h
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eq]
  have identity : u*d + v*L b - d = v*(L b - d) := by
    linarith only [congrArg (fun t : ℝ => t*d) s]
  rw [← sub_pos,identity,mul_pos_iff_of_pos_left hv,sub_pos]

theorem Quad.strictPlanar (g : Quad) : StrictPlanar g.v := by
  obtain ⟨n,nz,onPlane⟩ := g.plane (g.corners 0).1
  refine ⟨⟨n,nz,fun i => onPlane _ (g.corners i).1⟩,?_⟩
  intro i
  let t : Fin 3 → X := ![g.v i,g.v (i+1),g.v (i+2)]
  have dif := (by decide : ∀ i : Fin 4, i ≠ i+1 ∧ i+1 ≠ i+2 ∧ i+2 ≠ i) i
  have ind : AffineIndependent ℝ t := g.three _ _ _ dif.1 dif.2.1 dif.2.2
  obtain ⟨w,_,hw⟩ := TrianglePlanes.fourth t ind
  let v := (Fin.cons w t : Fin 4 → X)
  let L := TrianglePlanes.L hw 3
  let d := TrianglePlanes.d hw 3
  have eval (k) : L (v k) - d = if k = (3:Fin 4) then 1 else 0 :=
    (TrianglePlanes.equation hw (v k) 3).trans (TrianglePlanes.bary_vertex hw k 3)
  have e : L (g.v i) = d := sub_eq_zero.mp ((eval 1).trans (if_neg (by decide)))
  have f : L (g.v (i+1)) = d := sub_eq_zero.mp ((eval 2).trans (if_neg (by decide)))
  have p : d < L (g.v (i+2)) := sub_pos.mp ((eval 3).trans (if_pos rfl) ▸ zero_lt_one)
  obtain ⟨x,a,b⟩ := g.diagonals
  have across (j : Fin 4) : x ∈ openSegment ℝ (g.v j) (g.v (j+2)) := by
    fin_cases j
    · exact a
    · exact b
    · rw [openSegment_symm]
      exact a
    · rw [openSegment_symm]
      exact b
  refine ⟨L,d,e,f,?_⟩
  intro j h₀ h₁
  rcases (by decide : ∀ i j : Fin 4, j ≠ i → j ≠ i+1 → j = i+2 ∨ j = i+1+2)
      i j h₀ h₁ with rfl|rfl
  · exact p
  · exact (transfer_pos f (across (i+1))).mp ((transfer_pos e (across i)).mpr p)

namespace StrictPlanar
variable {v : Fin 4 → X} (h : StrictPlanar v)

private def first : Fin 4 → Fin 4 := ![3,1,0,2]

private theorem on_side : ∀ f : Fin 4, ∀ u : Corner,
    On f.castSucc.castSucc u ↔ index u = first f ∨ index u = first f + 1 := by
  decide

include h in
theorem prism : ∃ w, Nonempty (Planes (stack v (fun j => v j + w))) := by
  obtain ⟨⟨n,nz,flat⟩,sides⟩ := h
  obtain ⟨z,_,ne⟩ := FacetGeometry.off_plane isOpen_univ univ_nonempty nz 0
  let w := (n (z-0))⁻¹ • (z-0)
  have one : n w = 1 := by
    rw [show w = _ from rfl,map_smul,smul_eq_mul,inv_mul_cancel₀ ne]
  let p := stack v (fun j => v j + w)
  have height (u) : n (p u) = if u.2.2 then n (v 0) + 1 else n (v 0) := by
    unfold p stack
    split
    · rw [map_add,flat,one]
    · exact flat _
  have row (f : Fin 6) : ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ),
      (∀ u, On f u → L (p u) = d) ∧ (∀ u, ¬ On f u → d < L (p u)) := by
    by_cases lo : f = 4
    · subst f
      refine ⟨n,n (v 0),?_,?_⟩
      · intro u hu
        rw [height,if_neg ((by decide : ∀ u, On 4 u → u.2.2 ≠ true) u hu)]
      · intro u hu
        rw [height,if_pos ((by decide : ∀ u, ¬ On 4 u → u.2.2 = true) u hu)]
        exact lt_add_one _
    by_cases hi : f = 5
    · subst f
      refine ⟨-n,-(n (v 0)+1),?_,?_⟩
      · intro u hu
        rw [LinearMap.neg_apply,height,if_pos ((by decide : ∀ u, On 5 u → u.2.2 = true) u hu)]
      · intro u hu
        rw [LinearMap.neg_apply,height,if_neg ((by decide : ∀ u, ¬ On 5 u → u.2.2 ≠ true) u hu)]
        exact neg_lt_neg (lt_add_one _)
    obtain ⟨g,rfl⟩ := (by decide : ∀ f : Fin 6, f ≠ 4 → f ≠ 5 →
      ∃ g : Fin 4, f = g.castSucc.castSucc) f lo hi
    obtain ⟨M,c,left,right,strict⟩ := sides (first g)
    let L := M - M w • n
    have eval (u) : L (p u) = M (v (index u)) - M w * n (v 0) := by
      change M (p u) - M w * n (p u) = _
      rw [height]
      unfold p stack
      split
      · rw [map_add]
        ring
      · rfl
    refine ⟨L,c - M w * n (v 0),?_,?_⟩
    · intro u hu
      rw [eval]
      rcases (on_side g u).mp hu with e|e
      · rw [e,left]
      · rw [e,right]
    · intro u hu
      rw [eval]
      have no := mt (on_side g u).mpr hu
      exact sub_lt_sub_right (strict _ (fun e => no (.inl e)) (fun e => no (.inr e))) _
  choose L d eq pos using row
  exact ⟨w,⟨⟨L,d,eq,pos⟩⟩⟩

include h in
theorem exists_quad : ∃ g : Quad, g.v = v := by
  obtain ⟨w,⟨P⟩⟩ := h.prism
  refine ⟨P.quad 4,?_⟩
  funext j
  fin_cases j <;> rfl

end StrictPlanar

theorem strictPlanar_iff (v : Fin 4 → X) :
    StrictPlanar v ↔ ∃ g : Quad, g.v = v :=
  ⟨StrictPlanar.exists_quad,fun ⟨g,e⟩ => e ▸ g.strictPlanar⟩

#print axioms StrictPlanar
#print axioms Quad.strictPlanar
#print axioms StrictPlanar.prism
#print axioms StrictPlanar.exists_quad
#print axioms strictPlanar_iff
end PolyHex.Prescribed
