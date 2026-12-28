import FaceSums
import ToppPoint

/-!
At any point outside the vertices, a balanced family supported on the
interior faces through that point is either zero or the full ring around
an interior edge. The propagation argument does not assume a cyclic ordering.
-/
namespace PolyHex.Topp
open Cubical Prescribed Set
open scoped Classical
noncomputable section
variable {K : Set X} {n F q : ℕ} {Q : Grid K F q} {δ : Fin F → Bool}
    {r : Compatible Q δ n}

def RingAt (r : Compatible Q δ n) (x : X) : Prop :=
  ∃ i, ∃ j k : Fin 4, j ≠ k ∧ x ∈ opposite (r.vertices i) j ∧ x ∈ opposite (r.vertices i) k

theorem full_ring {x : X} (loc : LocalKernel K x) (miss : ∀ i, x ∉ range (r.vertices i))
    (z : Panel r → F2) (outside : ∀ f : Panel r, x ∉ f.val → z f = 0)
    (cycle : ∀ i, onCell Panel.left Panel.right z i = 0)
    (e : Panel r) (active : z e ≠ 0) :
    RingAt r x ∧ x ∉ frontier K ∧ ∀ f : Panel r, x ∈ f.val → z f = z e := by
  have absent (S : Set X) (no : x ∉ S) : extend z S = 0 := by
    by_cases h : S ∈ panels r
    · exact (extend_in z ⟨S,h⟩).trans (outside ⟨S,h⟩ no)
    exact extend_out z S h
  have hx : x ∈ e.val := by_contra fun no => active (outside e no)
  let w i j := extend z (opposite (r.vertices i) j)
  have zero i : ∑ k, w i k = 0 := (balance z i).symm.trans (cycle i)
  have same (i) {S D : Set X} (a : Facet (cell r i) S) (b : Facet (cell r i) D)
      (xs : x ∈ S) (xd : x ∈ D) : extend z S = extend z D := by
    obtain ⟨j,rfl,_⟩ := (tet_facet_iff (r.independent i) S).mp a
    obtain ⟨k,rfl,_⟩ := (tet_facet_iff (r.independent i) D).mp b
    by_cases jk : j = k
    · rw [jk]
    apply slots_eq (w i) (zero i) j k jk
    intro t jt kt
    apply absent
    intro xt
    exact kt (((no_three x (r.independent i) (miss i) j k t xs xd xt).resolve_left jk).resolve_left jt)
  have hit : RingAt r x := by
    obtain ⟨j,eq,_⟩ := (tet_facet_iff (r.independent e.left) e.val).mp e.at_left
    have val : w e.left j = z e := by unfold w; rw [eq,extend_in]
    obtain ⟨k,ne,ak⟩ := two_hits _ (zero e.left) j (by rw [val]; exact active)
    exact ⟨e.left,j,k,ne,eq.symm ▸ hx,by_contra fun no => ak (absent _ no)⟩
  let P i := ∀ S, Facet (cell r i) S → x ∈ S → extend z S = z e
  have start : P e.left := by
    intro S a xs
    exact (same _ a e.at_left xs hx).trans (extend_in z e)
  have all (i) (xi : x ∈ cell r i) : P i := by
    have xl := e.at_left.1.2.2.2.1 hx
    refine (incidentAgreement (asCover r) loc P ?_ e.left i xl xi).mp start
    intro u v xu xv uv big pu S b xs
    obtain ⟨a,_⟩ := r.common_internal uv big
    have a' := (r.common_internal uv.symm (by rw [inter_comm]; exact big)).1
    rw [inter_comm] at a'
    exact (same _ b a' xs ⟨xu,xv⟩).trans (pu _ a ⟨xu,xv⟩)
  refine ⟨hit,?_,?_⟩
  · intro boundary
    obtain ⟨⟨f,b⟩,h⟩ := (Q.triangle_skin δ x).mp boundary
    let S := halfQuad (Q.quad f) (δ f) b
    obtain ⟨⟨i,a⟩,sub⟩ := (r.skin S).mpr ⟨f,b,rfl⟩
    have ext0 := extend_out z S (fun mem => mem.2 sub)
    exact active ((all i (a.1.2.2.2.1 h) _ a h).symm.trans ext0)
  · intro f h
    exact (extend_in z f).symm.trans (all _ (f.at_left.1.2.2.2.1 h) _ f.at_left h)

def Punctures (r : Compatible Q δ n) : Set X :=
  (⋃ i, range (r.vertices i)) ∪ {x ∈ K | ¬ LocalKernel K x}

theorem punctures_finite (r : Compatible Q δ n) (d : Domain K) :
    (Punctures r).Finite :=
  (finite_iUnion (fun i => finite_range (r.vertices i))).union (finite_exceptions d Q)

theorem dual_potential (d : Domain K) (sc : SimplyConnectedSpace (↥K))
    (z : Panel r → F2)
    (test : ∀ x, (∀ i, x ∉ range (r.vertices i)) → RingAt r x → x ∉ frontier K →
      ∑ e : Panel r, z e * pointEdge x e.val = 0) :
    ∃ l : Fin n → F2, ∀ f : Panel r, l f.right - l f.left = z f := by
  have local_step (x : X) (hx : x ∈ K \ Punctures r) :
      StarExact (cell r) (Panel.Adj (r := r)) (Panel.jump z) x := by
    have loc : LocalKernel K x := by_contra fun bad => hx.2 (Or.inr ⟨hx.1,bad⟩)
    have miss (i) : x ∉ range (r.vertices i) :=
      fun m => hx.2 (Or.inl (mem_iUnion.mpr ⟨i,m⟩))
    apply Panel.exact_at z loc
    apply patchPotential Panel.left Panel.right Panel.ne (fun f : Panel r => x ∈ f.val)
    intro y out cyc
    by_cases nz : ∃ e, y e ≠ 0
    · obtain ⟨e,act⟩ := nz
      obtain ⟨edge,interior',same⟩ := full_ring loc miss y out cyc e act
      have h := congrArg (fun v => y e * v) (test x miss edge interior')
      simp only [Finset.mul_sum,mul_zero] at h
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro f _
      by_cases a : x ∈ f.val
      · rw [same f a]; simp [pointEdge,a]
      · rw [out f a]; simp [pointEdge,a]
    · push_neg at nz
      simp [nz]
  have away (i j) (adj : Panel.Adj (r := r) i j) :
      ((cell r i ∩ cell r j) \ Punctures r).Nonempty := by
    obtain ⟨e,rfl,rfl⟩ := adj
    rw [e.sides]
    by_contra no
    have sm : e.val ⊆ Punctures r := fun y h => by_contra fun hy => no ⟨y,h,hy⟩
    have fin := (punctures_finite r d).subset sm
    refine e.at_left.1.2.2.1.isPreconnected.infinite_of_nontrivial ?_ fin
    obtain ⟨v,hv,eq⟩ := r.facet_triangle e.at_left
    rw [← eq]
    exact ⟨v 0,subset_convexHull ℝ _ (mem_range_self 0),
      v 1,subset_convexHull ℝ _ (mem_range_self 1),
      fun h => (by decide : (0 : Fin 3) ≠ 1) (hv.injective h)⟩
  obtain ⟨l,hl⟩ := dual (cell r) (Panel.Adj (r := r)) (Panel.jump z) (Punctures r)
    d sc (fun _ => (finite_range _).isCompact_convexHull.isClosed)
    (fun _ => convex_convexHull ℝ _) (fun i => ⟨_,CenterSplit.center_mem (r.independent i)⟩)
    r.cover (punctures_finite r d) away local_step
  exact ⟨l,fun f => (hl _ _ ⟨f,rfl,rfl⟩).trans (Panel.jump_eq z f)⟩

#print axioms full_ring
#print axioms dual_potential
end
end PolyHex.Topp
