import FanInterpolation
import RimSeparation

/-!
# A single height assignment supporting every side of a fan

Any tip outside a side has at least one negative coefficient in the
coordinates given by the two endpoints relative to the apex. The strict
support at the opposite endpoint is then above the side interpolation.
This argument applies also when one coefficient is zero.
-/

namespace PolyHex.Prescribed.PlanarFan
open Set Cubical
open Cone (ray)

variable {I : Type} (P : PlanarFan I) {x y z : X} {h : X → ℝ}

private theorem coordinates (i : I) (hx : x ∈ P.B i) (hy : y ∈ P.B i)
    (ne : x ≠ y) (hz : z ∈ P.tips) :
    ∃ a b : ℝ, a • (x-P.v) + b • (y-P.v) = z-P.v := by
  have sub : range ![P.v,x,y] ⊆ Tri P.frame := by
    rintro _ ⟨j,rfl⟩
    fin_cases j
    · exact P.member
    · exact P.planar (P.base_sub i hx)
    · exact P.planar (P.base_sub i hy)
  have mem := plane_sub (P.side_independent i hx hy ne) sub (P.tips_planar hz)
  have ran : range ![P.v,x,y] = {P.v,x,y} := by
    simp only [Matrix.range_cons,range_eq_empty,singleton_union,union_empty]
  rw [ran] at mem
  have atv : P.v ∈ ({P.v,x,y} : Set X) := mem_insert _ _
  have vd := AffineSubspace.vsub_mem_direction mem (subset_affineSpan ℝ _ atv)
  rw [direction_affineSpan,vectorSpan_eq_span_vsub_set_right ℝ atv,
    image_insert_eq,image_pair,vsub_self,Submodule.span_insert_zero] at vd
  exact Submodule.mem_span_pair.mp vd

theorem positive_cone (i : I) (hx : x ∈ P.B i) (hy : y ∈ P.B i)
    (hz : z ∈ P.tips) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : a • (x-P.v) + b • (y-P.v) = z-P.v) : z ∈ P.B i := by
  have pos : 0 < a+b := by
    by_contra! le
    have az : a = 0 := by linarith
    have bz : b = 0 := by linarith
    exact P.tip_ne hz (sub_eq_zero.mp (by simpa [az,bz] using eq.symm))
  let q := (a/(a+b)) • x + (b/(a+b)) • y
  have hq : q ∈ P.B i := (P.convex i) hx hy (div_nonneg ha pos.le)
    (div_nonneg hb pos.le) (by rw [← add_div,div_self pos.ne'])
  have vec : (a+b) • (q-P.v) = z-P.v := by
    unfold q
    rw [smul_sub,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ pos.ne',
      mul_div_cancel₀ _ pos.ne',add_smul,← sub_add_sub_comm,← smul_sub,← smul_sub]
    exact eq
  have first : ray P.v (q-P.v) 1 ∈ P.B i := by
    simpa only [ray,one_smul,add_sub_cancel] using hq
  have last : ray P.v (q-P.v) (a+b) = z := by rw [ray,vec,add_sub_cancel]
  obtain ⟨j,hj⟩ := hz
  have same := P.ray_unique zero_lt_one ⟨i,first⟩ pos ⟨j,last.symm ▸ hj.1⟩
  rw [← same] at last
  exact last ▸ first

private theorem negative_support (s : P.Supports h) {f : X →ᵃ[ℝ] ℝ}
    (fv : f P.v = 0) (fx : f x = h x) (fy : f y = h y)
    (hx : x ∈ P.tips) (hy : y ∈ P.tips) (ne : x ≠ y) (hz : z ∈ P.tips)
    (nx : x ≠ z) {a b : ℝ} (neg : b < 0)
    (eq : a • (x-P.v) + b • (y-P.v) = z-P.v) : f z < h z := by
  obtain ⟨g,gx,strict⟩ := s x hx
  refine lt_trans ?_ (strict z hz nx)
  have atw (w : X) : f.linear (w-P.v) = f w := by
    have ha : f.linear (w-P.v) = f w - f P.v := f.linearMap_vsub _ _
    rwa [fv,sub_zero] at ha
  rw [← atw z,← eq,map_add,map_add,map_smul,map_smul,map_smul,map_smul,atw x,atw y,fx,fy,gx]
  exact add_lt_add_left (mul_lt_mul_of_neg_left (strict y hy ne) neg) _

theorem outside_side (s : P.Supports h) (i : I)
    (side : P.B i = segment ℝ x y) (ne : x ≠ y) {f : X →ᵃ[ℝ] ℝ}
    (fv : f P.v = 0) (fx : f x = h x) (fy : f y = h y)
    (hz : z ∈ P.tips) (outside : z ∉ P.B i) : f z < h z := by
  have ex : x ∈ (P.B i).extremePoints ℝ := by rw [side]; exact segment_endpoint x y
  have ey : y ∈ (P.B i).extremePoints ℝ := by rw [side,segment_symm]; exact segment_endpoint y x
  have tx : x ∈ P.tips := ⟨i,ex⟩
  have ty : y ∈ P.tips := ⟨i,ey⟩
  obtain ⟨a,b,eq⟩ := P.coordinates i ex.1 ey.1 ne hz
  rcases lt_or_ge b 0 with bn|bp
  · exact P.negative_support s fv fx fy tx ty ne hz (fun e => outside (e ▸ ex.1)) bn eq
  rcases lt_or_ge a 0 with an|ap
  · rw [add_comm] at eq
    exact P.negative_support s fv fy fx ty tx ne.symm hz (fun e => outside (e ▸ ey.1)) an eq
  · exact (outside (P.positive_cone i ex.1 ey.1 hz ap bp eq)).elim

theorem supports_guard (s : P.Supports h) : P.Guard h := by
  intro i more
  rcases P.base_cases i more with ⟨x,_,pt⟩ | ⟨x,_,y,_,ne,side⟩
  · have tx : x ∈ P.tips := by
      refine ⟨i,?_⟩
      rw [pt,← segment_same ℝ x]
      exact segment_endpoint x x
    obtain ⟨g,base,strict⟩ := s x tx
    let f := g.toAffineMap - AffineMap.const ℝ X (g P.v)
    have atw (w : X) : f w = g (w-P.v) := (map_sub g _ _).symm
    refine ⟨f,by rw [atw,sub_self,map_zero],?_,?_⟩
    · intro w _ hw
      rw [pt,mem_singleton_iff] at hw
      rw [hw,atw,base]
    · intro w hw miss
      rw [atw]
      exact strict w hw (fun e => miss (by rw [pt,e]; exact mem_singleton _))
  · have hx : x ∈ P.B i := by rw [side]; exact left_mem_segment _ _ _
    have hy : y ∈ P.B i := by rw [side]; exact right_mem_segment _ _ _
    obtain ⟨f,atw⟩ := interpolate (P.side_independent i hx hy ne) ![0,h x,h y]
    have fv : f P.v = 0 := atw 0
    have fx : f x = h x := atw 1
    have fy : f y = h y := atw 2
    refine ⟨f,fv,?_,fun _ => P.outside_side s i side ne fv fx fy⟩
    intro z hz hb
    have ez := P.tip_extreme i hz hb
    rw [side,← convexHull_pair] at ez
    rcases extremePoints_convexHull_subset ez with e | e
    · exact e.symm ▸ fx
    · exact (show z = y from e).symm ▸ fy

theorem guards : ∃ h, P.Guard h := by
  obtain ⟨h,s⟩ := P.supports_exist
  exact ⟨h,P.supports_guard s⟩

#print axioms positive_cone
#print axioms outside_side
#print axioms supports_guard
#print axioms guards

end PolyHex.Prescribed.PlanarFan
