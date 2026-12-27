import FacetGeometry
import NoncollinearSites
import ThinBarrier

/-!
# Finite contacts cannot separate a three-manifold

A relative half-ball about a chart centre stays connected when the
centre is deleted. The two legs of a polygonal path can be joined at
a point outside two lines, even in a boundary chart.
-/
namespace PolyHex.Prescribed
open Set Cubical

private theorem punctured_halfBall
    {c : X} (hc : c ∈ HalfSpace) {r : ℝ} (hr : 0 < r) :
    IsPreconnected ((Metric.ball c r ∩ HalfSpace) \ {c}) := by
  let S := Metric.ball c r ∩ HalfSpace
  have cv : Convex ℝ S := (convex_ball _ _).inter
    (convex_halfSpace_ge (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).isLinear 0)
  let W := Metric.ball c r ∩ {p : X | 0 < p 2}
  have ow : IsOpen W := Metric.isOpen_ball.inter
    (isOpen_lt continuous_const (continuous_apply 2))
  have nw : W.Nonempty := by
    obtain ⟨p,hp,a,b,ha,hb,_,rfl⟩ := FacetGeometry.near_point
      Metric.isOpen_ball (Metric.mem_ball_self (x := c) hr) (fun _ => 1)
    refine ⟨_,hp,?_⟩
    change 0 < a * c 2 + b * 1
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le hc) (mul_pos hb one_pos)
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  let L := fun a : X => (affineSpan ℝ ({a,c} : Set X) : Set X)
  have thin (a : X) : Thin (L a) :=
    Thin.of_collinear (collinear_of_span (collinear_pair ℝ a c) (Subset.refl _))
  obtain ⟨z,hz,zw⟩ := (Thin.dense ((thin x).union (thin y))).exists_mem_open ow nw
  have zs : z ∈ S := ⟨zw.1,(show 0 < z 2 from zw.2).le⟩
  have leg (a : X) (ha : a ∈ S \ {c}) (avoid : z ∉ L a) :
      segment ℝ a z ⊆ S \ {c} := by
    intro p hp
    refine ⟨cv.segment_subset ha.1 zs hp,?_⟩
    rintro (rfl : p = c)
    have h := (mem_segment_iff_wbtw.mp hp).collinear
    exact avoid (h.mem_affineSpan_of_mem_of_ne (by simp) (by simp) (by simp) ha.2)
  exact ⟨segment ℝ x z ∪ segment ℝ y z,
    union_subset (leg x hx (fun h => hz (Or.inl h))) (leg y hy (fun h => hz (Or.inr h))),
    Or.inl (left_mem_segment _ _ _),Or.inr (left_mem_segment _ _ _),
    IsPreconnected.union z (right_mem_segment _ _ _) (right_mem_segment _ _ _)
      (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected⟩

private theorem punctured_chart
    {K W : Set X} (m : Manifold K) {x : X} (xk : x ∈ K)
    (ow : IsOpen W) (xw : x ∈ W) :
    ∃ R D : Set X, IsOpen R ∧ x ∈ R ∧ (R ∩ K) \ {x} ⊆ D ∧
      D ⊆ (W ∩ K) \ {x} ∧ IsPreconnected D := by
  obtain ⟨U,V,uo,vo,xu,⟨e⟩⟩ := m x xk
  let a : ↥(U ∩ K) := ⟨x,xu,xk⟩
  let c := e a
  let f : ↥(V ∩ HalfSpace) → X := fun y => (e.symm y).val
  have cf : Continuous f := continuous_subtype_val.comp e.symm.continuous
  have fc : f c = x := congrArg Subtype.val (e.symm_apply_apply a)
  obtain ⟨s,hs,sub⟩ := Metric.isOpen_iff.mp (ow.preimage cf) c
    (show f c ∈ W by rw [fc]; exact xw)
  obtain ⟨t,ht,inc⟩ := Metric.isOpen_iff.mp vo c.val c.property.1
  let r := min s t
  have pos : 0 < r := lt_min hs ht
  let C := (Metric.ball c.val r ∩ HalfSpace) \ {c.val}
  have pc : IsPreconnected C := punctured_halfBall c.property.2 pos
  letI : PreconnectedSpace ↥C := isPreconnected_iff_preconnectedSpace.mp pc
  have inv (y : ↥C) : y.val ∈ V ∩ HalfSpace :=
    ⟨inc (Metric.ball_subset_ball (min_le_right s t) y.property.1.1),y.property.1.2⟩
  let j : ↥C → ↥(V ∩ HalfSpace) := fun y => ⟨y.val,inv y⟩
  have jc : Continuous j := continuous_subtype_val.subtype_mk inv
  let g : ↥(U ∩ K) → X := fun y => (e y).val
  have cg : Continuous g := continuous_subtype_val.comp e.continuous
  obtain ⟨u,hu,small⟩ := Metric.isOpen_iff.mp
    (Metric.isOpen_ball.preimage cg) a (Metric.mem_ball_self pos : g a ∈ Metric.ball c.val r)
  refine ⟨U ∩ Metric.ball x u,range (f ∘ j),uo.inter Metric.isOpen_ball,
    ⟨xu,Metric.mem_ball_self hu⟩,?_,?_,isPreconnected_range (cf.comp jc)⟩
  · rintro y ⟨⟨⟨yu,yb⟩,yk⟩,ne⟩
    let b : ↥(U ∩ K) := ⟨y,yu,yk⟩
    have diff : (e b).val ≠ c.val := fun h =>
      ne (congrArg Subtype.val (e.injective (Subtype.ext h : e b = e a)))
    have mem : (e b).val ∈ C :=
      ⟨⟨small (show b ∈ Metric.ball a u from yb),(e b).property.2⟩,diff⟩
    exact ⟨⟨_,mem⟩,congrArg Subtype.val (e.symm_apply_apply b)⟩
  · rintro _ ⟨y,rfl⟩
    have ball : j y ∈ Metric.ball c s :=
      Metric.ball_subset_ball (min_le_left s t) (show j y ∈ Metric.ball c r from y.property.1.1)
    refine ⟨⟨sub ball,(e.symm (j y)).property.2⟩,?_⟩
    intro eq
    have he : e.symm (j y) = e.symm c := Subtype.ext (Eq.trans eq fc.symm)
    exact y.property.2 (congrArg Subtype.val (e.symm.injective he))

/-- Two regular closed pieces covering a connected domain cannot meet only
    at finitely many points unless one piece is empty. -/
theorem finite_separator
    {K A B : Set X} (d : Domain K) (ac : IsClosed A) (bc : IsClosed B)
    (ar : closure (interior A) = A) (br : closure (interior B) = B)
    (cover : K = A ∪ B) (fin : (A ∩ B).Finite) : A = ∅ ∨ B = ∅ := by
  by_contra! h
  have ak : A ⊆ K := cover.symm ▸ (subset_union_left (s := A) (t := B))
  have bk : B ⊆ K := cover.symm ▸ (subset_union_right (s := A) (t := B))
  have meet {S : Set X} (sk : S ⊆ K) (ne : S.Nonempty) : (K ∩ S).Nonempty :=
    ne.mono (subset_inter sk (Subset.refl S))
  obtain ⟨x,xk,xa,xb⟩ := isPreconnected_closed_iff.mp d.connected.isPreconnected
    A B ac bc cover.subset (meet ak h.1) (meet bk h.2)
  let W := ((A ∩ B) \ {x})ᶜ
  have ow : IsOpen W := (fin.diff _).isClosed.isOpen_compl
  have xw : x ∈ W := fun h => h.2 rfl
  obtain ⟨R,D,ro,xr,sub,out,pc⟩ := punctured_chart d.manifold xk ow xw
  have touch {S : Set X} (sk : S ⊆ K) (reg : closure (interior S) = S)
      (xs : x ∈ S) : (D ∩ S).Nonempty := by
    have hit := mem_closure_iff.mp (reg.symm ▸ xs : x ∈ closure (interior S)) R ro xr
    obtain ⟨y,ne,yr,ys⟩ := (Thin.dense (Thin.singleton (a := x))).exists_mem_open
      (ro.inter isOpen_interior) hit
    exact ⟨y,sub ⟨⟨yr,sk (interior_subset ys)⟩,ne⟩,interior_subset ys⟩
  have dk : D ⊆ K := fun _ hy => (out hy).1.2
  obtain ⟨y,hy,hb⟩ := isPreconnected_closed_iff.mp pc A B ac bc
    (dk.trans cover.subset) (touch ak ar xa) (touch bk br xb)
  exact (out hy).1.1 ⟨hb,(out hy).2⟩

#print axioms finite_separator
#print axioms punctured_halfBall
#print axioms punctured_chart
end PolyHex.Prescribed
