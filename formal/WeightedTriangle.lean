import WeightedMedian
import WeightedHalfNet
import QuadNetJoin
import HexFilling

/-!
# The ten quadrilaterals of a mixed triangle

The median is cut at its own weighted point. Both halves induce the
same two segments there. On the outer boundary the only new vertex
is the weighted split of the edge opposite the singleton.
-/
namespace PolyHex.WeightedTriangle
open Set Cubical Prescribed
noncomputable section

abbrev Index := Σ _ : Bool, Fin 5
variable {v : Triple} {w : Weights} (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i)

def halves (b : Bool) : QuadNet (Tri (part v w b)) (Fin 5) :=
  WeightedHalf.net (part_indep hv hw b) (weights_pos hw b)

theorem seam_mid (v : Triple) (w : Weights) (b : Bool) :
    WeightedHalf.mid (part v w b) (weights w b) = seam v w := by
  rw [WeightedHalf.mid_eq]
  rfl

theorem leading (b : Bool) : (halves hv hw b).Edge (v 0) (seam v w) := by
  rw [← seam_mid v w b]
  exact WeightedHalf.edge_sd (part_indep hv hw b) (weights_pos hw b)

theorem trailing (b : Bool) : (halves hv hw b).Edge (seam v w) (split v w) := by
  rw [← seam_mid v w b]
  exact WeightedHalf.edge_dm (part_indep hv hw b) (weights_pos hw b)

include hv hw in
theorem intersection (b d : Bool) (ne : b ≠ d) :
    Tri (part v w b) ∩ Tri (part v w d) = segment ℝ (v 0) (split v w) := by
  cases b <;> cases d
  · exact (ne rfl).elim
  · exact part_inter hv hw
  · rw [inter_comm,part_inter hv hw]
  · exact (ne rfl).elim

theorem agree : QuadNet.Agree (halves hv hw) := by
  intro b d ne x hx hy
  have hm : seam v w ∈ segment ℝ (v 0) (split v w) :=
    openSegment_subset_segment ℝ _ _
      (cut_between _ _ (hw 0) (half_pos (add_pos (hw 1) (hw 2))))
  have h := (intersection hv hw b d ne).subset (mem_inter hx hy)
  rw [QuadNet.Edge.split hm] at h
  rcases h with h|h
  · exact ⟨_,_,h,leading hv hw b,leading hv hw d⟩
  · exact ⟨_,_,h,trailing hv hw b,trailing hv hw d⟩

include hv hw in
theorem separate (b d : Bool) (ne : b ≠ d) :
    ∃ a c, Tri (part v w b) ∩ Tri (part v w d) ⊆ segment ℝ a c :=
  ⟨_,_,(intersection hv hw b d ne).subset⟩

def net : QuadNet (Tri v) Index :=
  QuadNet.join (halves hv hw) (part_cover hw v) (agree hv hw) (separate hv hw)

theorem net_g (b k) : (net hv hw).g ⟨b,k⟩ = (halves hv hw b).g k := rfl

theorem side (b : Bool) : (net hv hw).Edge (v 0) (v (tip b)) := by
  obtain ⟨k,h⟩ := WeightedHalf.edge_si (part_indep hv hw b) (weights_pos hw b)
  exact ⟨⟨b,k⟩,h⟩

theorem half_edge (b : Bool) : (net hv hw).Edge (v (tip b)) (split v w) := by
  obtain ⟨k,h⟩ := WeightedHalf.edge_im (part_indep hv hw b) (weights_pos hw b)
  exact ⟨⟨b,k⟩,h⟩

theorem net_rat (rv : ∀ i, RationalPoint (v i)) (rw : Rational.Coords w) :
    (net hv hw).Rational := by
  rintro ⟨b,k⟩ j
  exact WeightedHalf.net_rat _ _ (part_rat rv rw b) (weights_rat rw b) k j

theorem card : Nat.card Index = 10 := by
  rw [Nat.card_eq_fintype_card]
  decide

variable {K : Set X} {I : Type}

def Carried (L : HexFilling K I) (v : Triple) (w : Weights) : Prop :=
  ∃ (hv : AffineIndependent ℝ v) (hw : ∀ i, 0 < w i),
    ∀ k, L.HasFacet (((net hv hw).g k).body)

theorem Carried.face {L : HexFilling K I} (h : Carried L v w) (k) :
    L.HasFacet (((net hv hw).g k).body) := by
  obtain ⟨_,_,f⟩ := h
  exact f k

theorem Carried.cover {L : HexFilling K I} (h : Carried L v w)
    (x) (hx : x ∈ Tri v) : ∃ E, x ∈ E ∧ L.HasFacet E ∧ E ⊆ Tri v := by
  obtain ⟨p,q,f⟩ := h
  obtain ⟨k,hk⟩ := ((net p q).covers x).mp hx
  exact ⟨_,hk,f k,(net p q).subset k⟩

#print axioms halves
#print axioms seam_mid
#print axioms leading
#print axioms trailing
#print axioms intersection
#print axioms agree
#print axioms separate
#print axioms net
#print axioms net_g
#print axioms side
#print axioms half_edge
#print axioms net_rat
#print axioms card
#print axioms Carried
#print axioms Carried.face
#print axioms Carried.cover
end
end PolyHex.WeightedTriangle
