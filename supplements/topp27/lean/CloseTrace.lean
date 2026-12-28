import PanelCycle
import ToppTrace

/-! Extending the alternating boundary assignment on a compatible triangulation. -/
namespace PolyHex.Topp
open Cubical Prescribed Set
open scoped Classical
noncomputable section
variable {K : Set X} {n F q : ℕ} {Q : Grid K F q}

def trim (K : Set X) : (Set X → F2) →ₗ[F2] (Set X → F2) where
  toFun u S := if S ⊆ frontier K then 0 else u S
  map_add' := by
    intro u v
    ext S
    by_cases h : S ⊆ frontier K <;> simp [h]
  map_smul' := by
    intro c u
    ext S
    by_cases h : S ⊆ frontier K <;> simp [h]

theorem trim_skin (u : Set X → F2) {S : Set X} (h : S ⊆ frontier K) :
    trim K u S = 0 := if_pos h

theorem trim_point {x : X} (h : x ∉ frontier K) : trim K (pointEdge x) = pointEdge x := by
  ext S
  by_cases a : S ⊆ frontier K
  · rw [trim_skin _ a]
    exact (if_neg (fun hx : x ∈ S => h (a hx))).symm
  · exact if_neg a

variable (r : Compatible Q (fun _ => false) n)

def adjust : (Set X → F2) →ₗ[F2] (Panel r → F2) where
  toFun u e := rim (trim K u) e.val
  map_add' := by
    intro u v
    ext e
    change rim (trim K (u + v)) e.val = rim (trim K u) e.val + rim (trim K v) e.val
    rw [map_add]
    exact (rim_linear e.val).map_add _ _
  map_smul' := by
    intro c u
    ext e
    change rim (trim K (c • u)) e.val = c • rim (trim K u) e.val
    rw [map_smul]
    exact (rim_linear e.val).map_smul _ _

theorem trace_outer (S : Set X) (fac : ∃ i, Facet (cell r i) S) (sub : S ⊆ frontier K) :
    rim (surfaceValue Q) S = 0 := by
  obtain ⟨f,b,rfl⟩ := (r.skin S).mp ⟨fac,sub⟩
  exact surface_closed Q f b

theorem extension (d : Domain K) (sc : SimplyConnectedSpace (↥K)) :
    ∃ u : Set X → F2, (∀ S, S ⊆ frontier K → u S = surfaceValue Q S) ∧
      ∀ i j, rim u (opposite (r.vertices i) j) = 0 := by
  let w := fun e : Panel r => rim (surfaceValue Q) e.val
  have van : ∀ i, onCell Panel.left Panel.right w i = 0 :=
    cell_sum (rim (surfaceValue Q)) (trace_outer r) (fun i => rim_sum _ (r.independent i))
  have obstruction (z : Panel r → F2) (hz : ∀ u, ∑ e, z e * adjust r u e = 0) :
      ∃ l : Fin n → F2, ∀ f : Panel r, l f.right - l f.left = z f := by
    apply dual_potential d sc
    intro x miss hit away
    refine Eq.trans ?_ (hz (pointEdge x))
    apply Finset.sum_congr rfl
    intro e _
    change _ = z e * rim (trim K (pointEdge x)) e.val
    rw [trim_point away, rim_point (asCover r) x miss hit e.property.1]
  obtain ⟨u,hu⟩ := solveBoundary Panel.left Panel.right Panel.ne (adjust r) w van obstruction
  refine ⟨surfaceValue Q + trim K u,?_,?_⟩
  · intro S hx
    rw [Pi.add_apply,trim_skin _ hx,add_zero]
  intro i j
  let S := opposite (r.vertices i) j
  have a : Facet (cell r i) S := opposite_facet (r.independent i) j
  refine ((rim_linear S).map_add (surfaceValue Q) (trim K u)).trans ?_
  by_cases b : S ⊆ frontier K
  · have h : rim (trim K u) S = 0 := by
      refine rim_edges _ (r.facet_triangle a) ?_
      intro x hx y hy
      exact trim_skin _ ((a.1.2.2.1.segment_subset hx hy).trans b)
    exact (congrArg₂ (· + ·) (trace_outer r S ⟨i,a⟩ b) h).trans (zero_add _)
  exact hu ⟨S,⟨i,a⟩,b⟩

include r in
theorem gridColor (d : Domain K) (sc : SimplyConnectedSpace (↥K)) :
    ∃ c : X → F2, ∀ f j, c ((Q.quad f).v j) ≠ c ((Q.quad f).v (j+1)) := by
  obtain ⟨u,bd,eq⟩ := extension r d sc
  have closed : ClosedOnTets (asCover r) (edgeVal u) :=
    fun i => closed_tet u (r.independent i) (eq i)
  obtain ⟨c,hc⟩ := integrateTets (asCover r) sc _ closed
  refine ⟨c,fun f j => ?_⟩
  obtain ⟨i,hi,hj⟩ := realise_side r f j
  have h := hc i _ hi _ hj
  have sides : segment ℝ ((Q.quad f).v j) ((Q.quad f).v (j+1)) ⊆ frontier K :=
    fun x hx => (Q.skin x).mpr ⟨f,((Q.quad f).sides j).1 hx⟩
  have ne : (Q.quad f).v j ≠ (Q.quad f).v (j+1) :=
    fun e => (by decide : ∀ j : Fin 4, j ≠ j+1) j ((Q.quad f).inj e)
  rw [edgeVal,if_neg ne,bd _ sides,surface_side] at h
  intro same
  rw [same,sub_self] at h
  exact zero_ne_one h

#print axioms extension
#print axioms gridColor
end
end PolyHex.Topp
