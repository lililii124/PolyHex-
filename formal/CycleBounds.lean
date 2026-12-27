import CycleBoundary

/-!
# Singular boundaries only use edges contained in the domain

Testing one unoriented path class isolates a single geometric edge by
injectivity of the segment table. Thus even for a nonclosed set K, a
bounding edge selection can be converted to a directed singular chain.
-/

namespace PolyHex.Prescribed
open Cubical Parity
variable {K : Set X} {F q : ℕ} {v : Fin q → Bool}

private theorem equivalent_of_rep {p a : Singular.Path}
    (h : Singular.representative p = Singular.representative a) :
    Singular.EquivalentPath p a := by
  have e := Singular.represents p
  rw [h] at e
  exact Singular.pathSetoid.iseqv.trans e
    (Singular.pathSetoid.iseqv.symm (Singular.represents a))

private theorem eqOn_line {x y z t : X}
    (h : Set.EqOn (Singular.line x y) (Singular.line z t) (Set.Icc 0 1)) :
    x = z ∧ y = t := by
  have a := h (Set.left_mem_Icc.mpr zero_le_one)
  have b := h (Set.right_mem_Icc.mpr zero_le_one)
  simpa [Singular.line] using And.intro a b

private theorem map_equivalent {p a : Singular.Path}
    (hp : Set.MapsTo p (Set.Icc 0 1) K) (e : Singular.EquivalentPath p a) :
    Set.MapsTo a (Set.Icc 0 1) K := by
  intro t ht
  rcases e with h | h
  · rw [← h ht]
    exact hp ht
  · rw [← h ht]
    exact hp (show 1 - t ∈ Set.Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)

namespace Grid
variable (Q : Grid K F q)

/-- One unoriented path class cannot contain two different grid edges. -/
theorem representative_injective : Function.Injective (fun i =>
    Singular.representative (Singular.line (Q.edges i).1 (Q.edges i).2)) := by
  intro i j h
  apply Q.different
  change segment ℝ (Q.edges i).1 (Q.edges i).2 = segment ℝ (Q.edges j).1 (Q.edges j).2
  rcases equivalent_of_rep h with e | e
  · obtain ⟨a, b⟩ := eqOn_line e
    rw [a, b]
  · rw [Singular.rev_line] at e
    obtain ⟨a, b⟩ := eqOn_line e
    rw [a, b, segment_symm]

theorem selected_mapsTo (h : Singular.Bounds K Q.edges v) (j : Fin q) (hj : v j = true) :
    Set.MapsTo (Singular.line (Q.edges j).1 (Q.edges j).2) (Set.Icc 0 1) K := by
  classical
  let edge (i : Fin q) := Singular.line (Q.edges i).1 (Q.edges i).2
  let check (p : Singular.Path) := decide (p = Singular.representative (edge j))
  let w (p : Singular.Path) := check (Singular.representative p)
  have one : selectedEdges (fun i => v i && w (edge i)) = {j} := by
    ext i
    rw [mem_selectedEdges, Bool.and_eq_true, Finset.mem_singleton]
    constructor
    · exact fun a => Q.representative_injective (of_decide_eq_true a.2)
    · rintro rfl
      exact ⟨hj, decide_eq_true rfl⟩
  by_contra outside
  have away (p : Singular.Path) (into : Set.MapsTo p (Set.Icc 0 1) K) : w p = false := by
    apply Bool.eq_false_iff.mpr
    intro hw
    exact outside (map_equivalent into (equivalent_of_rep (of_decide_eq_true hw)))
  have A : Singular.A ∈ Singular.Δ := by
    constructor
    · intro i
      fin_cases i <;> simp [Singular.A]
    · simp [Singular.A]
  have B : Singular.B ∈ Singular.Δ := by
    constructor
    · intro i
      fin_cases i <;> simp [Singular.B]
    · simp [Singular.B]
  have C : Singular.C ∈ Singular.Δ := by
    constructor
    · intro i
      fin_cases i <;> simp [Singular.C]
    · simp [Singular.C]
  have rim (s : Singular.Simplex K) : Singular.rim w s = false := by
    have side {u t : X} (hu : u ∈ Singular.Δ) (ht : t ∈ Singular.Δ) :
        w (Singular.side s.map u t) = false := away _ (Singular.onSide s hu ht).into
    unfold Singular.rim
    rw [side A B, side B C, side C A]
    rfl
  obtain ⟨chain, valid⟩ := h
  have vanishes : total chain (Singular.rim w) = false := by
    clear valid
    induction chain with
    | nil => rfl
    | cons s chain ih =>
      rw [total, rim, ih]
      rfl
  have zero : dot v (fun i => w (edge i)) = false :=
    (valid w (Singular.representative_test check)).symm.trans vanishes
  rw [dot_as_parity, parity_false_iff, one, Finset.card_singleton] at zero
  exact Nat.one_ne_zero zero

end Grid

private theorem dot_selected {a b : Fin q → Bool}
    (h : ∀ j, v j = true → a j = b j) : dot v a = dot v b := by
  rw [dot_as_parity, dot_as_parity]
  apply congrArg Boundary.parity
  funext i
  cases e : v i with
  | false => rfl
  | true => rw [h i e]

/-- A single selected edge supplies a harmless replacement for all
    unselected entries of the edge table during orientation correction. -/
private theorem directed_of_selected {edges : Fin q → X × X} (h : Singular.Bounds K edges v)
    (into : ∀ j, v j = true →
      Set.MapsTo (Singular.line (edges j).1 (edges j).2) (Set.Icc 0 1) K) :
    Singular.DirectedBounds K edges v := by
  by_cases any : ∃ j, v j = true
  · obtain ⟨j, hj⟩ := any
    let use (i : Fin q) := if v i then edges i else edges j
    have same (i : Fin q) (hi : v i = true) : use i = edges i := if_pos hi
    have maps (i : Fin q) :
        Set.MapsTo (Singular.line (use i).1 (use i).2) (Set.Icc 0 1) K := by
      by_cases hi : v i = true
      · rw [same i hi]
        exact into i hi
      · unfold use
        rw [if_neg hi]
        exact into j hj
    have changeTable (w : Singular.Path → Bool) :
        dot v (fun i => w (Singular.line (use i).1 (use i).2)) =
          dot v (fun i => w (Singular.line (edges i).1 (edges i).2)) :=
      dot_selected fun i hi => by rw [same i hi]
    have newBound : Singular.Bounds K use v := by
      obtain ⟨chain, valid⟩ := h
      exact ⟨chain, fun w t => (valid w t).trans (changeTable w).symm⟩
    obtain ⟨chain, valid⟩ := (Singular.directed_iff_bounds K use v maps).mpr newBound
    exact ⟨chain, fun w t => (valid w t).trans (changeTable w)⟩
  · refine ⟨[], fun w _ => ?_⟩
    rw [total, dot_as_parity]
    symm
    apply Necessity.parity_of_zero
    intro j
    rw [Bool.eq_false_iff.mpr (fun e => any ⟨j, e⟩)]
    rfl

theorem Grid.bounds_iff_nullBoundary (Q : Grid K F q) (v : Fin q → Bool) :
    Singular.Bounds K Q.edges v ↔ NullBoundary Q v := by
  have count : Singular.DirectedBounds K Q.edges v ↔ NullBoundary Q v :=
    Singular.directed_iff_counts K Q.edges v
  exact ⟨fun h => count.mp (directed_of_selected h (Q.selected_mapsTo h)),
    fun h => (count.mpr h).forget⟩

theorem NullBoundary.mapsTo {Q : Grid K F q} (h : NullBoundary Q v) (j : Fin q)
    (hj : v j = true) :
    Set.MapsTo (Singular.line (Q.edges j).1 (Q.edges j).2) (Set.Icc 0 1) K :=
  Q.selected_mapsTo ((Q.bounds_iff_nullBoundary v).mpr h) j hj

#print axioms Grid.representative_injective
#print axioms Grid.selected_mapsTo
#print axioms Grid.bounds_iff_nullBoundary
#print axioms NullBoundary.mapsTo

end PolyHex.Prescribed
