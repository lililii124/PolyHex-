import CycleOrientation

/-!
# Finite sets of unordered geometric edges

An edge is the two-element set of its endpoints. The incidence count
uses membership of a point in this pair. To compare with a directed
singular chain we can order the pairs arbitrarily.
-/

namespace PolyHex.Prescribed
open Cubical
variable {K : Set X} {F q : ℕ}

namespace Unordered

noncomputable def degree (E : Finset (Set X)) (x : X) : ℕ := by
  classical
  exact (E.filter fun e => x ∈ e).card

def EvenDegrees (E : Finset (Set X)) : Prop :=
  ∀ x : X, degree E x % 2 = 0

def Orders (E : Finset (Set X)) (d : Set X → X × X) : Prop :=
  ∀ e ∈ E, {(d e).1, (d e).2} = e

def Directed (K : Set X) (E : Finset (Set X)) (d : Set X → X × X) : Prop :=
  ∃ chain : List (Singular.Simplex K), ∀ a : Singular.Path,
    (Singular.directedSides chain).countP (Singular.pathIndicator a) % 2 =
      (E.filter fun e => Singular.pathIndicator a (Singular.line (d e).1 (d e).2) = true).card % 2

def Bounds (K : Set X) (E : Finset (Set X)) : Prop :=
  ∃ d, Orders E d ∧ Directed K E d

end Unordered

private theorem selectedPaths_count (edges : Fin q → X × X) (v : Fin q → Bool)
    (w : Singular.Path → Bool) :
    (Singular.selectedPaths edges v).countP w =
      ((selectedEdges v).filter fun j =>
        w (Singular.line (edges j).1 (edges j).2) = true).card := by
  unfold selectedEdges
  rw [Finset.filter_filter, Finset.card_filter]
  induction q with
  | zero => simp [Singular.selectedPaths]
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    let p := Singular.line (edges 0).1 (edges 0).2
    let e : Fin n → X × X := fun j => edges j.succ
    let t : Fin n → Bool := fun j => v j.succ
    change ((if v 0 then [p] else []) ++ Singular.selectedPaths e t).countP w =
      (if v 0 = true ∧ w p = true then 1 else 0) +
        ∑ j, if t j = true ∧ w (Singular.line (e j).1 (e j).2) = true then 1 else 0
    rw [List.countP_append, ih]
    cases v 0 <;> simp [List.countP_cons]

namespace Grid
variable (Q : Grid K F q)

def edgePair : Fin q ↪ Set X where
  toFun j := {(Q.edges j).1, (Q.edges j).2}
  inj' := by
    intro i j h
    apply Q.different
    change segment ℝ (Q.edges i).1 (Q.edges i).2 = segment ℝ (Q.edges j).1 (Q.edges j).2
    rw [← convexHull_pair, ← convexHull_pair]
    exact congrArg (convexHull ℝ) h

def unorderedEdges : Finset (Set X) := Finset.univ.map Q.edgePair

theorem mem_unorderedEdges (e : Set X) :
    e ∈ Q.unorderedEdges ↔ ∃ f j, e = {(Q.quad f).v j, (Q.quad f).v (j+1)} := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h
    obtain ⟨f, _, _, use⟩ := Q.twice i
    obtain ⟨j, eq⟩ := (use f).mpr (Or.inl rfl)
    refine ⟨f, j, ?_⟩
    rw [← eq]
    change {(Q.edges (Q.face_edge f j)).1, (Q.edges (Q.face_edge f j)).2} = _
    rcases Q.ends f j with a | a
    · rw [a]
    · rw [a]
      exact Set.pair_comm _ _
  · rintro ⟨f, j, rfl⟩
    refine Finset.mem_map.mpr ⟨Q.face_edge f j, Finset.mem_univ _, ?_⟩
    change {(Q.edges (Q.face_edge f j)).1, (Q.edges (Q.face_edge f j)).2} = _
    rcases Q.ends f j with a | a
    · rw [a]
    · rw [a]
      exact Set.pair_comm _ _

theorem pair_subsets (E : Finset (Set X)) :
    E ⊆ Q.unorderedEdges ↔ ∃ s : Finset (Fin q), s.map Q.edgePair = E := by
  classical
  constructor
  · intro h
    refine ⟨Finset.univ.filter fun j => Q.edgePair j ∈ E, ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
      exact (Finset.mem_filter.mp hi).2
    · intro he
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp (h he)
      exact Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩, rfl⟩
  · rintro ⟨s, rfl⟩
    exact Finset.map_subset_map.mpr (Finset.subset_univ s)

theorem degree_pairs (s : Finset (Fin q)) (x : X) :
    Unordered.degree (s.map Q.edgePair) x = Q.degree s x := by
  classical
  unfold Unordered.degree degree
  rw [Finset.filter_map, Finset.card_map]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  change x ∈ ({(Q.edges j).1, (Q.edges j).2} : Set X) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]

theorem evenDegrees_pairs (s : Finset (Fin q)) :
    Unordered.EvenDegrees (s.map Q.edgePair) ↔ Q.IsCycle s :=
  forall_congr' fun x => by rw [Q.degree_pairs s x]

theorem order_pairs (s : Finset (Fin q)) : ∃ d, Unordered.Orders (s.map Q.edgePair) d := by
  refine ⟨Function.extend Q.edgePair Q.edges (fun _ => (0, 0)), ?_⟩
  intro e he
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp he
  rw [Q.edgePair.injective.extend_apply]
  rfl

theorem directed_pairs (s : Finset (Fin q)) {d : Set X → X × X}
    (valid : Unordered.Orders (s.map Q.edgePair) d) :
    Unordered.Directed K (s.map Q.edgePair) d ↔ Q.BoundsChain s := by
  let e (j : Fin q) := if j ∈ s then d (Q.edgePair j) else Q.edges j
  have align (j : Fin q) : e j = Q.edges j ∨ e j = (Q.edges j).swap := by
    by_cases hj : j ∈ s
    · have ep := valid _ (Finset.mem_map.mpr ⟨j, hj, rfl⟩)
      change {(d (Q.edgePair j)).1, (d (Q.edgePair j)).2} =
        ({(Q.edges j).1, (Q.edges j).2} : Set X) at ep
      unfold e
      rw [if_pos hj]
      rcases Set.pair_eq_pair_iff.mp ep with a | a
      · exact Or.inl (Prod.ext a.1 a.2)
      · exact Or.inr (Prod.ext a.1 a.2)
    · exact Or.inl (if_neg hj)
  have same : SameEdges Q (Q.orient e align) := align
  rw [same.boundsChain_iff]
  unfold Unordered.Directed BoundsChain
  apply exists_congr
  intro chain
  apply forall_congr'
  intro a
  rw [selectedPaths_count, selectedEdges_mask, Finset.filter_map, Finset.card_map]
  have sameFilter :
      s.filter (fun j => Singular.pathIndicator a
        (Singular.line (d (Q.edgePair j)).1 (d (Q.edgePair j)).2) = true) =
      s.filter (fun j => Singular.pathIndicator a (Singular.line (e j).1 (e j).2) = true) := by
    apply Finset.filter_congr
    intro j hj
    unfold e
    rw [if_pos hj]
  exact congrArg (fun t : Finset (Fin q) =>
    (Singular.directedSides chain).countP (Singular.pathIndicator a) % 2 = t.card % 2)
      sameFilter |>.to_iff

theorem bounds_pairs (s : Finset (Fin q)) :
    Unordered.Bounds K (s.map Q.edgePair) ↔ Q.BoundsChain s := by
  constructor
  · rintro ⟨d, valid, chain⟩
    exact (Q.directed_pairs s valid).mp chain
  · intro h
    obtain ⟨d, valid⟩ := Q.order_pairs s
    exact ⟨d, valid, (Q.directed_pairs s valid).mpr h⟩

theorem bounds_iff_order {E : Finset (Set X)} (sub : E ⊆ Q.unorderedEdges)
    {d : Set X → X × X} (valid : Unordered.Orders E d) :
    Unordered.Bounds K E ↔ Unordered.Directed K E d := by
  obtain ⟨s, rfl⟩ := (Q.pair_subsets E).mp sub
  exact (Q.bounds_pairs s).trans (Q.directed_pairs s valid).symm

theorem bounds_evenDegrees {E : Finset (Set X)} (sub : E ⊆ Q.unorderedEdges)
    (bound : Unordered.Bounds K E) : Unordered.EvenDegrees E := by
  obtain ⟨s, rfl⟩ := (Q.pair_subsets E).mp sub
  exact (Q.evenDegrees_pairs s).mpr (Q.boundsChain_isCycle ((Q.bounds_pairs s).mp bound))

def CycleConditions : Prop :=
  F % 2 = 0 ∧ ∀ E ⊆ Q.unorderedEdges,
    Unordered.EvenDegrees E → Unordered.Bounds K E → E.card % 2 = 0

theorem conditions_iff_unordered : Conditions Q ↔ Q.CycleConditions := by
  rw [Q.conditions_iff_edge_sets, CycleConditions]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h E sub
    obtain ⟨s, rfl⟩ := (Q.pair_subsets E).mp sub
    rw [Q.evenDegrees_pairs, Q.bounds_pairs, Finset.card_map]
    exact h s
  · intro h s
    specialize h _ ((Q.pair_subsets _).mpr ⟨s, rfl⟩)
    rw [Q.evenDegrees_pairs, Q.bounds_pairs, Finset.card_map] at h
    exact h

#print axioms mem_unorderedEdges
#print axioms pair_subsets
#print axioms degree_pairs
#print axioms directed_pairs
#print axioms bounds_pairs
#print axioms bounds_iff_order
#print axioms bounds_evenDegrees
#print axioms conditions_iff_unordered

end Grid
end PolyHex.Prescribed
