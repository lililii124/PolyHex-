import StarLink
import LocalKernel
import Visibility
import KernelMarks
import TrianglePlanes

/-!
# From local visibility to an open kernel of the closed star

For b in a tetrahedron through v, choose a point y on the open segment
from v to b close to v. A short step from y toward a viewpoint z enters
a tetrahedron containing y. Face-to-face contact forces that tetrahedron
to contain both v and b. Its non-apex barycentric coordinates only increase
if the same step starts at b instead. Positivity of the apex coordinate
at z is secured by finitely many open conditions near v.
-/

namespace PolyHex.Prescribed.Refined
open Set Cubical Visibility TrianglePlanes
noncomputable section

variable {K : Set X} {F q T : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  (t : Refined Q diag T) {v y z b : X} {U : Set X}

private theorem inward_open (op : IsOpen U) (hy : y ∈ U) (z : X) :
    Inward U z y := by
  apply sector_inward
  exact ⟨U,∅,op,hy,fun _ h => False.elim h,fun _ h _ => h⟩

/-- Near any point, only tetrahedra containing that point can occur. -/
theorem incident_near (y : X) :
    ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
      ∀ x ∈ V, ∀ i, x ∈ Tet (t.vertices i) → y ∈ Tet (t.vertices i) := by
  let I := {i : Fin T // y ∉ Tet (t.vertices i)}
  let V := (⋃ i : I, Tet (t.vertices i.val))ᶜ
  have op : IsOpen V := (isClosed_iUnion_of_finite (fun i : I =>
    (finite_range (t.vertices i.val)).isClosed_convexHull)).isOpen_compl
  refine ⟨V,op,?_,?_⟩
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact i.property hi
  · intro x hx i hi
    by_contra miss
    exact hx (mem_iUnion.mpr ⟨⟨i,miss⟩,hi⟩)

/-- Keep the viewpoint on the apex side of each opposite plane. -/
def apexRegion (v : X) : Set X :=
  {z | ∀ i a, t.vertices i a = v → 0 < bary (t.independent i) z a}

theorem apexRegion_open (v : X) : IsOpen (t.apexRegion v) := by
  unfold apexRegion
  rw [setOf_forall]
  refine isOpen_iInter_of_finite fun i => ?_
  rw [setOf_forall]
  refine isOpen_iInter_of_finite fun a => ?_
  by_cases eq : t.vertices i a = v
  · simp only [eq,forall_const]
    have hc : Continuous (fun z => bary (t.independent i) z a) := by
      simp_rw [← equation]
      exact (L (t.independent i) a).continuous_on_pi.sub continuous_const
    exact isOpen_lt continuous_const hc
  · simp [eq]

theorem mem_apexRegion (v : X) : v ∈ t.apexRegion v := by
  intro i a eq
  rw [← eq,bary_vertex,if_pos rfl]
  exact zero_lt_one

private theorem tet_iff {p : Fin 4 → X} (hp : AffineIndependent ℝ p) (b : X) :
    b ∈ Tet p ↔ ∀ a, 0 ≤ bary hp b a := by
  have test := face_test hp b univ
  rw [image_univ] at test
  simp only [mem_univ,not_true_eq_false,false_implies,implies_true,and_true] at test
  simp_rw [← equation,sub_nonneg]
  exact test

private theorem bary_step {p : Fin 4 → X} (hp : AffineIndependent ℝ p)
    (b z : X) (s : ℝ) (a : Fin 4) :
    bary hp (point b z s) a = (1-s) * bary hp b a + s * bary hp z a := by
  simp only [← equation,point,map_add,map_smul,smul_eq_mul]
  ring

/-- Lift a short step from an intermediate point y to a step of the same
    length in parameter space from b. This also covers b equal to the apex. -/
theorem lift_step {p : Fin 4 → X} (hp : AffineIndependent ℝ p) (a : Fin 4)
    (hb : b ∈ Tet p) (hz : 0 < bary hp z a) {s r : ℝ} (hs : s ≤ 1) (hr : r ∈ Icc (0:ℝ) 1)
    (step : point (point (p a) b s) z r ∈ Tet p) :
    point b z r ∈ Tet p := by
  rw [tet_iff hp] at hb step ⊢
  intro i
  rw [bary_step]
  have h := sub_nonneg.mpr hr.2
  by_cases eq : a = i
  · subst i
    exact add_nonneg (mul_nonneg h (hb a)) (mul_nonneg hr.1 hz.le)
  · have old := step i
    rw [bary_step,bary_step,bary_vertex,if_neg eq,mul_zero,zero_add] at old
    exact old.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (hb i) hs) h) _)

/-- Interior points of a segment in one tetrahedron cannot enter another
    tetrahedron without both endpoints belonging to it. -/
theorem segment_transfer (i j : Fin T) (hv : v ∈ Tet (t.vertices i))
    (hb : b ∈ Tet (t.vertices i)) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hy : point v b s ∈ Tet (t.vertices j)) :
    v ∈ Tet (t.vertices j) ∧ b ∈ Tet (t.vertices j) := by
  have seg : point v b s ∈ openSegment ℝ v b :=
    ⟨1-s,s,sub_pos.mpr hs.2,hs.1,sub_add_cancel _ _,rfl⟩
  have inside := (convex_convexHull ℝ _).openSegment_subset hv hb seg
  obtain ⟨hv',hb'⟩ := (t.contact i j).2 hv hb ⟨inside,hy⟩ seg
  exact ⟨hv'.2,hb'.2⟩

/-- The small-step conclusion holds at every point of the star, and the
    receiving tetrahedron need not be the initially chosen one. -/
theorem star_inward (hv : v ∈ t.Extra) (op : IsOpen U) (near : v ∈ U)
    (hz : z ∈ t.apexRegion v) (see : ∀ y ∈ U ∩ K, segment ℝ y z ⊆ K)
    (hb : b ∈ t.star v) : Inward (t.star v) z b := by
  obtain ⟨i,hi,hb⟩ := hb
  obtain ⟨s,hs,nearby⟩ := inward_open op near b 1 zero_lt_one
  let y := point v b s
  have inside : y ∈ K := (t.cover y).mpr ⟨i,(convex_convexHull ℝ _)
    hi hb (sub_nonneg.mpr hs.2.le) hs.1.le (sub_add_cancel 1 s)⟩
  obtain ⟨V,vop,vy,incident⟩ := t.incident_near y
  intro ε hε
  obtain ⟨r,hr,inV⟩ := inward_open vop vy z (min ε 1) (lt_min hε zero_lt_one)
  obtain ⟨small,unit⟩ := lt_min_iff.mp hr.2
  have step : point y z r ∈ K := see y ⟨nearby,inside⟩
    ⟨1-r,r,sub_nonneg.mpr unit.le,hr.1.le,sub_add_cancel _ _,rfl⟩
  obtain ⟨j,hj⟩ := (t.cover _).mp step
  have hy : point v b s ∈ Tet (t.vertices j) := incident _ inV j hj
  obtain ⟨vj,bj⟩ := t.segment_transfer i j hi hb hs hy
  obtain ⟨a,apex⟩ := t.vertex_transfer hv j vj
  refine ⟨r,⟨hr.1,small⟩,j,vj,lift_step (t.independent j) a bj (hz j a apex)
    hs.2.le ⟨hr.1.le,unit.le⟩ ?_⟩
  rw [apex]
  exact hj

/-- The open set of viewpoints can still be chosen with v in its closure. -/
theorem star_viewpoints (hv : v ∈ t.Extra) (localVis : LocalKernel K v) :
    ∃ W : Set X, IsOpen W ∧ v ∈ closure W ∧ W ⊆ t.star v ∧
      ∀ z ∈ W, Cone.Visible (t.star v) z := by
  obtain ⟨U,W,op,near,wop,lim,see⟩ := localVis
  have open' := (t.apexRegion_open v).inter wop
  have closed := (t.star_compact v).isClosed
  have steps : ∀ z ∈ t.apexRegion v ∩ W, ∀ b ∈ frontier (t.star v),
      Inward (t.star v) z b := by
    intro z hz b hb
    exact t.star_inward hv op near hz.1 (fun y hy => see y hy z hz.2)
      (closed.frontier_subset hb)
  exact ⟨_,open',(t.apexRegion_open v).inter_closure ⟨t.mem_apexRegion v,lim⟩,
    fun z hz => center_mem (t.star_nonempty hv) (sees_of_local closed (steps z hz)),
    fun _ hz => visible_of_local closed open' hz steps⟩

theorem star_kernel (hv : v ∈ t.Extra) (localVis : LocalKernel K v) :
    HasKernel (t.star v) := by
  obtain ⟨W,op,lim,sub,vis⟩ := t.star_viewpoints hv localVis
  exact ⟨W,op,Nonempty.of_closure ⟨v,lim⟩,sub,vis⟩

#print axioms incident_near
#print axioms apexRegion_open
#print axioms mem_apexRegion
#print axioms lift_step
#print axioms segment_transfer
#print axioms star_inward
#print axioms star_viewpoints
#print axioms star_kernel

end
end PolyHex.Prescribed.Refined
