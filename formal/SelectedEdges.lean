import Prescribed
import Frame

/-! Selected base edges and the weight reconciliation used on one path. -/

namespace PolyHex.Prescribed.Grid

open Cubical Set

variable {K : Set X} {F q : ℕ} (Q : Grid K F q)

def edge (j : Fin q) : Set X := segment ℝ (Q.edges j).1 (Q.edges j).2

def edgeEnds (j : Fin q) : Set X := {(Q.edges j).1, (Q.edges j).2}

/-- A contact of two original edges is extreme on either edge. Only use
    incidence with their own quadrilaterals and the face intersection law. -/
theorem edge_contact (j k : Fin q) : IsExtreme ℝ (Q.edge j) (Q.edge j ∩ Q.edge k) := by
  obtain ⟨f, _, hj⟩ := Q.side j
  obtain ⟨g, _, hk⟩ := Q.side k
  refine ⟨inter_subset_left, ?_⟩
  intro x hx y hy z hz hs
  obtain ⟨xg,yg⟩ := (Q.meet f g).2 (hj.1 hx) (hj.1 hy) ⟨hj.1 hz.1, hk.1 hz.2⟩ hs
  obtain ⟨xk,yk⟩ := hk.2 xg.2 yg.2 hz.2 hs
  exact ⟨⟨hx,xk⟩, ⟨hy,yk⟩⟩

private theorem span_ends {a b x y : X} (ne : x ≠ y)
    (hx : x ∈ ({a,b} : Set X)) (hy : y ∈ ({a,b} : Set X)) :
    segment ℝ x y = segment ℝ a b := by
  change x = a ∨ x = b at hx
  change y = a ∨ y = b at hy
  rcases hx with rfl | rfl <;> rcases hy with hy | hy
  · exact (ne hy.symm).elim
  · rw [hy]
  · rw [hy, segment_symm]
  · exact (ne hy.symm).elim

private theorem extreme_end {a b x : X} (h : x ∈ (segment ℝ a b).extremePoints ℝ) :
    x ∈ ({a,b} : Set X) := by
  have either := (mem_extremePoints_iff_forall_segment.mp h).2 a
    (left_mem_segment ℝ a b) b (right_mem_segment ℝ a b) h.1
  exact either.imp Eq.symm Eq.symm

/-- If the first edge is contained in the second, both its endpoints
    are extreme points of the second. Distinct endpoints exhaust that pair. -/
theorem edge_inclusion {j k : Fin q} (sub : Q.edge j ⊆ Q.edge k) : j = k := by
  have ex := Q.edge_contact k j
  rw [inter_eq_self_of_subset_right sub] at ex
  obtain ⟨_, ne, _⟩ := Q.side j
  have a := segment_endpoint (Q.edges j).1 (Q.edges j).2
  have b := segment_endpoint (Q.edges j).2 (Q.edges j).1
  rw [segment_symm] at b
  exact Q.different (span_ends ne (extreme_end (ex.extremePoints_subset_extremePoints a))
    (extreme_end (ex.extremePoints_subset_extremePoints b)))

theorem edge_open_disjoint {j k : Fin q} (ne : j ≠ k) :
    Disjoint (openSegment ℝ (Q.edges j).1 (Q.edges j).2) (Q.edge k) := by
  apply disjoint_left.mpr
  intro z hz hk
  obtain ⟨hx,hy⟩ := (Q.edge_contact j k).2 (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _) ⟨openSegment_subset_segment ℝ _ _ hz,hk⟩ hz
  exact ne (Q.edge_inclusion ((convex_segment _ _).segment_subset hx.2 hy.2))

private theorem at_end {a b z : X} (hz : z ∈ segment ℝ a b)
    (no : z ∉ openSegment ℝ a b) : z ∈ ({a,b} : Set X) := by
  obtain ⟨s,t,hs,ht,sum,rfl⟩ := hz
  rcases hs.eq_or_lt with eq | pos
  · subst s
    rw [zero_add] at sum
    rw [sum,zero_smul,one_smul,zero_add]
    simp
  rcases ht.eq_or_lt with eq | pos'
  · subst t
    rw [add_zero] at sum
    rw [sum,zero_smul,one_smul,add_zero]
    simp
  exact (no ⟨s,t,pos,pos',sum,rfl⟩).elim

private theorem ends_in (j : Fin q) : Q.edgeEnds j ⊆ Q.edge j := by
  intro z hz
  change z = (Q.edges j).1 ∨ z = (Q.edges j).2 at hz
  rcases hz with rfl | rfl
  · exact left_mem_segment ℝ _ _
  · exact right_mem_segment ℝ _ _

theorem edge_intersection {j k : Fin q} (ne : j ≠ k) :
    Q.edge j ∩ Q.edge k = Q.edgeEnds j ∩ Q.edgeEnds k ∧
      (Q.edge j ∩ Q.edge k).Subsingleton := by
  have eq : Q.edge j ∩ Q.edge k = Q.edgeEnds j ∩ Q.edgeEnds k := by
    apply Subset.antisymm
    · rintro z ⟨hz,hk⟩
      exact ⟨at_end hz (fun h => disjoint_left.mp (Q.edge_open_disjoint ne) h hk),
        at_end hk (fun h => disjoint_left.mp (Q.edge_open_disjoint ne.symm) h hz)⟩
    · exact inter_subset_inter (Q.ends_in j) (Q.ends_in k)
  refine ⟨eq, ?_⟩
  rw [eq]
  intro x hx y hy
  by_contra diff
  exact ne (Q.different ((span_ends diff hx.1 hy.1).symm.trans (span_ends diff hx.2 hy.2)))

#print axioms edge_contact
#print axioms edge_inclusion
#print axioms edge_open_disjoint
#print axioms edge_intersection

/-- Choose one side on each prescribed quadrilateral. Distinctness
    here is combinatorial, with no geometric separation postulate. -/
structure Selection where
  pick : Fin F → Fin 4
  distinct : Function.Injective (fun f => Q.face_edge f (pick f))

theorem selection_exists : Nonempty Q.Selection := by
  obtain ⟨pick, h⟩ := Q.matching
  exact ⟨⟨pick,h⟩⟩

namespace Selection

variable {Q} (s : Q.Selection) {f g : Fin F}

def edgeId (f : Fin F) := Q.face_edge f (s.pick f)

def vertices (f : Fin F) : Set X :=
  {(Q.quad f).v (s.pick f), (Q.quad f).v (s.pick f+1)}

theorem vertices_eq (f : Fin F) : s.vertices f = Q.edgeEnds (s.edgeId f) := by
  unfold vertices edgeEnds edgeId
  rcases Q.ends f (s.pick f) with eq | eq
  · rw [eq]
  · rw [eq]
    ext x
    simp [or_comm]

theorem selected_intersection (ne : f ≠ g) :
    Q.edge (s.edgeId f) ∩ Q.edge (s.edgeId g) = s.vertices f ∩ s.vertices g ∧
      (s.vertices f ∩ s.vertices g).Subsingleton := by
  obtain ⟨eq, unique⟩ := Q.edge_intersection
    (show s.edgeId f ≠ s.edgeId g from fun same => ne (s.distinct same))
  rw [s.vertices_eq f, s.vertices_eq g, ← eq]
  exact ⟨rfl,unique⟩

/-- A nonempty intersection consists of exactly one point, with explicit
    membership in the two cyclically indexed pairs of base corners. -/
theorem unique_common (ne : f ≠ g)
    (hit : (Q.edge (s.edgeId f) ∩ Q.edge (s.edgeId g)).Nonempty) :
    ∃ z, z ∈ s.vertices f ∧ z ∈ s.vertices g ∧
      Q.edge (s.edgeId f) ∩ Q.edge (s.edgeId g) = {z} := by
  obtain ⟨eq,sub⟩ := s.selected_intersection ne
  rw [eq] at hit ⊢
  obtain ⟨z,hz⟩ := hit
  exact ⟨z,hz.1,hz.2,Set.Subset.antisymm
    (fun _ hx => sub hx hz) (singleton_subset_iff.mpr hz)⟩

theorem selected_open_disjoint (ne : f ≠ g) :
    Disjoint (openSegment ℝ ((Q.quad f).v (s.pick f)) ((Q.quad f).v (s.pick f+1)))
      (Q.edge (s.edgeId g)) := by
  have h := Q.edge_open_disjoint
    (show Q.face_edge f (s.pick f) ≠ s.edgeId g from fun same => ne (s.distinct same))
  rcases Q.ends f (s.pick f) with eq | eq
  · rw [eq] at h
    exact h
  · rw [eq,openSegment_symm] at h
    exact h

theorem path_weights (ne : f ≠ g) (w v : X → ℝ)
    (hw : ∀ x ∈ s.vertices f, 0 < w x) (hv : ∀ x ∈ s.vertices g, 0 < v x) :
    ∃ (r : ℝ) (u : X → ℝ), 0 < r ∧ (∀ x, 0 < u x) ∧
      (∀ x ∈ s.vertices f, u x = w x) ∧ (∀ x ∈ s.vertices g, u x = r * v x) :=
  Frame.path_weights _ _ w v hw hv (s.selected_intersection ne).2

end Selection

#print axioms selection_exists
#print axioms Selection.selected_intersection
#print axioms Selection.unique_common
#print axioms Selection.selected_open_disjoint
#print axioms Selection.path_weights

/-- Keep the four original corners in their given cyclic order. The
    fifth point is the actual apex supplied by the coarse decomposition. -/
def pyramid (f : Fin F) (z : X) : Frame.Five → X :=
  ![(Q.quad f).v 0, (Q.quad f).v 1, (Q.quad f).v 2, (Q.quad f).v 3, z]

private theorem base_weights (f : Fin F) (z : X) :
    ∃ w, Frame.Balanced (Q.pyramid f z) w :=
  Frame.diagonal_weights (Q.quad f).diagonals

namespace Selection

variable {Q} (s : Q.Selection) {f g : Fin F}

private noncomputable def sourceWeight (f : Fin F) (w : Frame.Four → ℝ) (x : X) : ℝ := by
  classical
  exact if x = (Q.quad f).v (s.pick f) then w (s.pick f) else w (s.pick f + 1)

private theorem sourceWeight_pos {z : X} {w : Frame.Four → ℝ}
    (hw : Frame.Balanced (Q.pyramid f z) w) (x : X) :
    0 < s.sourceWeight f w x := by
  unfold sourceWeight
  split <;> exact hw.positive _

private theorem sourceWeight_at (f : Fin F) (w : Frame.Four → ℝ) {j : Fin 4}
    (hj : j = s.pick f ∨ j = s.pick f + 1) :
    s.sourceWeight f w ((Q.quad f).v j) = w j := by
  unfold sourceWeight
  rcases hj with rfl | rfl
  · exact if_pos rfl
  · have ne : (Q.quad f).v (s.pick f + 1) ≠ (Q.quad f).v (s.pick f) := by
      intro eq
      exact (by decide : ∀ i : Fin 4, i+1 ≠ i) (s.pick f) ((Q.quad f).inj eq)
    exact if_neg ne

/-- A projective frame of the pyramid whose three denominators on the
    selected lateral face agree with the weight function on actual points. -/
def Fits (f : Fin F) (z : X) (u : X → ℝ) : Prop :=
  ∃ (e : Projection.H ≃ₗ[ℝ] Projection.H) (w : Frame.Five → ℝ),
    Frame.Realizes e.toLinearMap Frame.referencePyramid (Q.pyramid f z) w ∧
    Projection.D e.toLinearMap (Frame.referencePyramid 4) = u z ∧
    ∀ j : Fin 4, j = s.pick f ∨ j = s.pick f + 1 →
      Projection.D e.toLinearMap (Frame.referencePyramid j.castSucc) = u ((Q.quad f).v j)

private theorem apexWeight_at (w : Frame.Four → ℝ) (a : ℝ) (j : Fin 4) :
    Frame.apexWeight w a j.castSucc = w j := by
  fin_cases j <;> rfl

/-- Choose the apex denominator before rescaling the whole chart. The
    common multiplier corrects the two base values together. -/
private theorem fitted {z : X} (ind : AffineIndependent ℝ (Frame.framePart (Q.pyramid f z)))
    {w : Frame.Four → ℝ} (hw : Frame.Balanced (Q.pyramid f z) w)
    {u : X → ℝ} (hu : ∀ x, 0 < u x) {r : ℝ} (hr : 0 < r)
    (sync : ∀ x ∈ s.vertices f, u x = r * s.sourceWeight f w x) : s.Fits f z u := by
  have chart := Frame.pyramid _ _ Frame.referencePyramid_independent ind
    Frame.referencePyramid_diagonals hw (u z / r) (div_pos (hu z) hr)
  have scaled := chart.rescaled r hr
  refine ⟨_,_,scaled, ?_, ?_⟩
  · exact (scaled.denominators 4).trans (mul_div_cancel₀ (u z) hr.ne')
  · intro j hj
    have mem : (Q.quad f).v j ∈ s.vertices f := by
      rcases hj with eq | eq <;> simp [vertices,eq]
    rw [scaled.denominators, apexWeight_at, sync _ mem, s.sourceWeight_at f w hj]

/-- The two ends of one actual path admit a common positive weight
    function. Every intermediate tetrahedral frame can use those same
    weights at its own vertices, independently of the order of traversal. -/
theorem synchronize (ne : f ≠ g) (a b : X)
    (ha : AffineIndependent ℝ (Frame.framePart (Q.pyramid f a)))
    (hb : AffineIndependent ℝ (Frame.framePart (Q.pyramid g b))) :
    ∃ u : X → ℝ, (∀ x, 0 < u x) ∧ s.Fits f a u ∧ s.Fits g b u ∧
      ∀ p : Frame.Four → X, AffineIndependent ℝ p →
        ∃ e : Projection.H ≃ₗ[ℝ] Projection.H,
          Frame.Realizes e.toLinearMap Frame.referenceTetra p (fun i => u (p i)) := by
  obtain ⟨w,hw⟩ := Q.base_weights f a
  obtain ⟨v,hv⟩ := Q.base_weights g b
  obtain ⟨r,u,hr,hu,left,right⟩ := s.path_weights ne (s.sourceWeight f w)
    (s.sourceWeight g v) (fun x _ => s.sourceWeight_pos hw x)
    (fun x _ => s.sourceWeight_pos hv x)
  refine ⟨u,hu, s.fitted ha hw hu one_pos ?_, s.fitted hb hv hu hr right, ?_⟩
  · intro x hx
    rw [one_mul,left x hx]
  · intro p hp
    exact Frame.from_reference_tetra p hp (fun i => u (p i)) (fun i => hu (p i))

end Selection

#print axioms Selection.synchronize

end PolyHex.Prescribed.Grid
