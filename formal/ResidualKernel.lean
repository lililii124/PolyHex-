import CoarseMesh
import LocalKernel

/-!
# Local kernels after removing the pyramid interiors

Inside K at most one closed pyramid can meet a sufficiently small
neighborhood. Its interior reflected about the test point gives an
open set of viewpoints for the remaining tetrahedra.
-/

namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

def rest : Set X := ⋃ i : p.Leftover, Tet (r.vertices i.val)

theorem rest_iff (x : X) : x ∈ p.rest ↔ ∃ i : p.Leftover, x ∈ p.region (.inr i) :=
  mem_iUnion

theorem rest_compact : IsCompact p.rest :=
  isCompact_iUnion (fun i : p.Leftover => p.compact (.inr i))

theorem rest_subset : p.rest ⊆ K := by
  intro x hx
  obtain ⟨i,hi⟩ := (p.rest_iff x).mp hx
  exact p.region_sub (.inr i) hi

theorem rest_misses (f : Fin F) : Disjoint p.rest (interior (p.region (.inl f))) := by
  refine disjoint_left.mpr ?_
  intro x hx inside
  obtain ⟨i,hi⟩ := (p.rest_iff x).mp hx
  exact Sum.inr_ne_inl (p.private_point (.inl f) x inside (.inr i) hi)

theorem one_pyramid {x : X} (xi : x ∈ interior K) (f g : Fin F)
    (hf : x ∈ p.region (.inl f)) (hg : x ∈ p.region (.inl g)) : f = g := by
  by_contra ne
  have base := ((p.inter (mem_univ f) (mem_univ g) ne).subset ⟨hf,hg⟩).1
  exact ((Q.skin x).mpr ⟨f,base⟩).2 xi

/-- In a small interior ball only regions incident to the center can occur. -/
theorem incident_ball {x : X} (xi : x ∈ interior K) :
    ∃ B : Set X, IsOpen B ∧ x ∈ B ∧ Convex ℝ B ∧ B ⊆ interior K ∧
      ∀ y ∈ B, ∀ j, y ∈ p.region j → x ∈ p.region j := by
  let J := {j : p.Index // x ∉ p.region j}
  let R := ⋃ j : J, p.region j.val
  have cl : IsClosed R := isClosed_iUnion_of_finite (fun j => (p.compact j.val).isClosed)
  have miss : x ∉ R := by
    intro h
    obtain ⟨j,hit⟩ := mem_iUnion.mp h
    exact j.property hit
  obtain ⟨d,pos,sub⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter cl.isOpen_compl)
    x ⟨xi,miss⟩
  have cv : Convex ℝ (Metric.ball x d) := by
    have h := (normSeminorm ℝ X).convex_ball x d
    rw [ball_normSeminorm] at h
    exact h
  refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self pos,cv,sub.trans inter_subset_left,?_⟩
  intro y hy j hj
  by_contra no
  exact (sub hy).2 (mem_iUnion.mpr ⟨⟨j,no⟩,hj⟩)

/-- If a point on the segment to a reflected viewpoint were in G, mixing
    it with the original viewpoint would put an interior point of G on the
    segment from y to x. -/
private theorem reflected_miss {G : Set X} {x y w : X}
    (cv : Convex ℝ G) (zw : x+x-w ∈ interior G)
    (safe : Disjoint (segment ℝ y x) (interior G))
    {a b : ℝ} (pa : 0 ≤ a) (pb : 0 < b) (mass : a+b = 1) :
    a • y + b • w ∉ G := by
  intro hit
  have den : 0 < 1+b := add_pos one_pos pb
  have total : 1/(1+b) + b/(1+b) = 1 := by rw [← add_div,div_self den.ne']
  have inner := cv.openSegment_self_interior_subset_interior hit zw
    (show (1/(1+b) : ℝ) • (a • y + b • w) + (b/(1+b)) • (x+x-w) ∈
      openSegment ℝ (a • y + b • w) (x+x-w) from
      ⟨_,_,one_div_pos.mpr den,div_pos pb den,total,rfl⟩)
  refine disjoint_left.mp safe ?_ inner
  refine ⟨a/(1+b),(b+b)/(1+b),div_nonneg pa den.le,
    div_nonneg (add_nonneg pb.le pb.le) den.le,?_,?_⟩
  · rw [← add_div,← add_assoc,mass,div_self den.ne']
  · funext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    ring

theorem reflected_kernel {G B S : Set X} {x : X}
    (op : IsOpen B) (xb : x ∈ B) (cb : Convex ℝ B)
    (xg : x ∈ G) (cg : Convex ℝ G) (full : (interior G).Nonempty)
    (out : B \ G ⊆ S) (sep : Disjoint S (interior G))
    (rad : ∀ y ∈ B ∩ S, segment ℝ y x ⊆ S) : LocalKernel S x := by
  let reflect : X → X := fun y => x+x-y
  have cont : Continuous reflect := continuous_const.sub continuous_id
  let W := reflect ⁻¹' interior G
  have lim : x ∈ closure W := by
    obtain ⟨c,hc⟩ := full
    apply mem_closure_iff.mpr
    intro D od xd
    have atx : x ∈ reflect ⁻¹' D := by
      rw [mem_preimage,show reflect x = x from add_sub_cancel_right x x]
      exact xd
    obtain ⟨u,hu,line⟩ := FacetGeometry.near_point (od.preimage cont) atx c
    refine ⟨reflect u,hu,?_⟩
    change x+x-(x+x-u) ∈ interior G
    rw [sub_sub_cancel]
    exact cg.openSegment_self_interior_subset_interior xg hc line
  refine ⟨B,B ∩ W,op,xb,op.inter (isOpen_interior.preimage cont),
    op.inter_closure ⟨xb,lim⟩,?_⟩
  rintro y hy w hw _ ⟨a,b,pa,pb,mass,rfl⟩
  rcases pb.eq_or_lt with zero|pos
  · rw [← zero,add_zero] at mass
    rw [← zero,mass,one_smul,zero_smul,add_zero]
    exact hy.2
  · exact out ⟨cb hy.1 hw.1 pa pb mass,
      reflected_miss cg hw.2 (sep.mono_left (rad y hy)) pa pos mass⟩

theorem rest_kernel {x : X} (xi : x ∈ interior K) (_xr : x ∈ p.rest) :
    LocalKernel p.rest x := by
  obtain ⟨B,op,xb,cb,sub,near⟩ := p.incident_ball xi
  have rad : ∀ y ∈ B ∩ p.rest, segment ℝ y x ⊆ p.rest := by
    rintro y ⟨hy,hit⟩
    obtain ⟨i,hi⟩ := (p.rest_iff y).mp hit
    have seg := (p.convex (.inr i)).segment_subset hi (near y hy _ hi)
    exact fun w hw => (p.rest_iff w).mpr ⟨i,seg hw⟩
  have own (y) (hy : y ∈ B) (out : y ∉ p.rest) :
      ∃ f, x ∈ p.region (.inl f) ∧ y ∈ p.region (.inl f) := by
    obtain ⟨i,hi⟩ := (p.cover y).mp (interior_subset (sub hy))
    rcases i with f|j
    · exact ⟨f,near y hy _ hi,hi⟩
    · exact (out ((p.rest_iff y).mpr ⟨j,hi⟩)).elim
  by_cases all : B ⊆ p.rest
  · exact ⟨B,B,op,xb,op,subset_closure xb,
      fun _ hy _ hw => (cb.segment_subset hy.1 hw).trans all⟩
  obtain ⟨y,hy,out⟩ := not_subset.mp all
  obtain ⟨f,xf,_⟩ := own y hy out
  refine reflected_kernel op xb cb xf (p.convex _) (p.interior_nonempty _) ?_
    (p.rest_misses f) rad
  rintro w ⟨hw,miss⟩
  by_contra outside
  obtain ⟨g,xg,wg⟩ := own w hw outside
  have eq := p.one_pyramid xi f g xf xg
  exact miss (eq.symm ▸ wg)

#print axioms incident_ball
#print axioms reflected_kernel
#print axioms rest_kernel
#print axioms rest_iff
#print axioms rest_compact
#print axioms rest_subset
#print axioms rest_misses
#print axioms one_pyramid

end PolyHex.Prescribed.Peaks
