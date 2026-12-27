import ColorSeparation
import ResidualDual

/-!
# Connectivity through whole triangular facets

Start with a predicate constant across adjacent remaining tetrahedra.
A local separation argument makes it constant at every interior contact.
The four neighbors of a pyramid all contain its apex, so the predicate
extends to the pyramid without creating any new interior discontinuity.
The manifold charts exclude a final separation at a finite set of corners.
-/
namespace PolyHex.Prescribed.Peaks
open Set Cubical
variable {K : Set X} {F q U : ℕ} {Q : Grid K F q} {diag : Fin F → Bool}
  {r : Compatible Q diag U} {z : Fin F → X} (p : Peaks r univ z)

theorem interior_agreement (L : p.Leftover → Prop)
    (step : ∀ i j, p.Adjacent i j → L i → L j) {x : X} (xi : x ∈ interior K)
    (i j : p.Leftover) (hi : x ∈ p.chunk i) (hj : x ∈ p.chunk j) : L i ↔ L j := by
  have thin (a b : p.Leftover) (la : L a) (lb : ¬ L b) :
      Collinear ℝ (p.chunk a ∩ p.chunk b) := by
    by_contra big
    have ne : a ≠ b := fun e => lb (e ▸ la)
    exact lb (step a b (p.adj_of_large a b ne big) la)
  have xr := (p.rest_iff x).mpr ⟨i,hi⟩
  exact local_colors p.chunk (fun k => (p.compact (.inr k)).isClosed)
    (fun k => p.convex (.inr k)) (fun k => p.interior_nonempty (.inr k)) p.rest_iff L
      thin (p.rest_kernel xi xr) i j hi hj

noncomputable def anchor : p.Index → p.Leftover :=
  Sum.elim (fun f => p.neighbor f 0) id

theorem across_side (L : p.Leftover → Prop)
    (step : ∀ i j, p.Adjacent i j → L i → L j) {x : X} (xi : x ∈ interior K)
    (f : Fin F) (j : p.Leftover) (hf : x ∈ p.region (.inl f)) (hj : x ∈ p.chunk j) :
    L (p.neighbor f 0) ↔ L j := by
  obtain ⟨a,ha⟩ := p.by_side xi f j hf hj
  have around := p.interior_agreement L step (p.inside f (mem_univ f)) _ _
    (p.neighbor_apex f 0) (p.neighbor_apex f a)
  exact around.trans (p.interior_agreement L step xi _ _ ha hj)

theorem agreement (d : Domain K) (L : p.Leftover → Prop)
    (step : ∀ i j, p.Adjacent i j → L i → L j) (i j : p.Leftover) : L i ↔ L j := by
  have same : ∀ x ∈ interior K, ∀ a b, x ∈ p.region a → x ∈ p.region b →
      (L (p.anchor a) ↔ L (p.anchor b)) := by
    rintro x hx (a|a) (b|b) ha hb
    · rw [p.one_pyramid hx a b ha hb]
    · exact p.across_side L step hx a b ha hb
    · exact (p.across_side L step hx b a hb ha).symm
    · exact p.interior_agreement L step hx a b ha hb
  exact global_colors p.region (fun a => (p.compact a).isClosed) p.convex
    p.interior_nonempty p.cover (fun a => L (p.anchor a)) d (finite_exceptions d Q)
      same (.inr i) (.inr j)

theorem dual_connected (d : Domain K) (i j : p.Leftover) :
    Relation.ReflTransGen p.Adjacent i j := by
  have eq := p.agreement d (Relation.ReflTransGen p.Adjacent i)
    (fun _ _ step walk => walk.tail step) i j
  exact eq.mp .refl

theorem has_leftover (d : Domain K) : Nonempty p.Leftover := by
  obtain ⟨x,hx⟩ := d.connected.nonempty
  obtain ⟨i,_⟩ := (p.cover x).mp hx
  exact ⟨p.anchor i⟩

#print axioms interior_agreement
#print axioms anchor
#print axioms across_side
#print axioms agreement
#print axioms dual_connected
#print axioms has_leftover
end PolyHex.Prescribed.Peaks
