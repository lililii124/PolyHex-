import TurnRoof

/-!
# Exact boundary traces of the four pyramid bands

The integer certificate puts every vertex of each internal plate
strictly inside the reference pyramid. Convexity then puts the full
plates in its interior. Joining a boundary plate to an interior one
retains just the former on the frontier.
-/
namespace PolyHex.Turns
open Set

theorem inside_real {d : ℤ} {p : Point} (hd : 0 < d) (h : inside d p = true) :
    p.real d ∈ interior roof := by
  simp only [inside,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hz,hx⟩,hx'⟩,hy⟩,hy'⟩ := h
  have den : 0 < (d : ℝ) := by exact_mod_cast hd
  apply strict_interior
  · exact div_pos (by exact_mod_cast hz) den
  · change (p.z : ℝ)/d + (p.x : ℝ)/d < 72
    rw [← add_div,div_lt_iff₀ den]
    exact_mod_cast hx
  · change (p.z : ℝ)/d - (p.x : ℝ)/d < 72
    rw [← sub_div,div_lt_iff₀ den]
    exact_mod_cast hx'
  · change (p.z : ℝ)/d + (p.y : ℝ)/d < 72
    rw [← add_div,div_lt_iff₀ den]
    exact_mod_cast hy
  · change (p.z : ℝ)/d - (p.y : ℝ)/d < 72
    rw [← sub_div,div_lt_iff₀ den]
    exact_mod_cast hy'

theorem layer_interior (b : Bool) (k : Fin 5) (lo : k ≠ 0) (hi : k ≠ 4) (j : Fin 4) :
    layer b k j ∈ interior roof := by
  have cert : containment (turn b) = true := by
    cases b
    · exact containment_both.1
    · exact containment_both.2
  simp only [containment,Bool.and_eq_true] at cert
  have hit : (caps b k).vertex j ∈ corners (caps b k) := by
    fin_cases j <;> simp [corners,Quad.vertex]
  apply inside_real (den_pos b)
  apply List.all_eq_true.mp cert.1.1
  have mid : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases mid with rfl|rfl|rfl
  · exact List.mem_append.mpr (Or.inl hit)
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl hit)))
  · exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hit)))

theorem plate_interior (b : Bool) (k : Fin 5) (lo : k ≠ 0) (hi : k ≠ 4) :
    plate b k ⊆ interior roof := by
  apply convexHull_min _ roof_convex.interior
  rintro _ ⟨j,rfl⟩
  exact layer_interior b k lo hi j

theorem plate_sub (b : Bool) (k : Fin 5) : plate b k ⊆ roof := by
  by_cases lo : k = 0
  · rw [lo,plate_zero]
    exact base_frontier.trans roof_compact.isClosed.frontier_subset
  by_cases hi : k = 4
  · rw [hi,plate_last]
    exact aperture_frontier.trans roof_compact.isClosed.frontier_subset
  exact (plate_interior b k lo hi).trans interior_subset

theorem band_sub (b : Bool) (k : Fin 4) : band b k ⊆ roof := by
  rw [band_hull]
  exact convexHull_min (union_subset (plate_sub _ _) (plate_sub _ _)) roof_convex

theorem band_interior (b : Bool) (k : Fin 4) (lo : k ≠ 0) (hi : k ≠ 3) :
    band b k ⊆ interior roof := by
  rw [band_hull]
  have middle : k = 1 ∨ k = 2 := by omega
  rcases middle with rfl|rfl
  · exact convexHull_min (union_subset (plate_interior b 1 (by decide) (by decide))
      (plate_interior b 2 (by decide) (by decide))) roof_convex.interior
  · exact convexHull_min (union_subset (plate_interior b 2 (by decide) (by decide))
      (plate_interior b 3 (by decide) (by decide))) roof_convex.interior

/-- A convex portion of the frontier can be joined to an arbitrary set of
    interior points without introducing any new contact with the boundary. -/
theorem boundary_join {K A B : Set Cubical.X} (closed : IsClosed K)
    (cv : Convex ℝ K) (ca : Convex ℝ A) (a : A ⊆ frontier K) (b : B ⊆ interior K) :
    convexHull ℝ (A ∪ B) ∩ frontier K = A := by
  have sub := a.trans closed.frontier_subset
  have mix : Convex ℝ (A ∪ interior K) := by
    apply convex_iff_openSegment_subset.mpr
    rintro x (hx|hx) y (hy|hy) z hz
    · exact Or.inl (ca.openSegment_subset hx hy hz)
    · exact Or.inr (cv.openSegment_self_interior_subset_interior (sub hx) hy hz)
    · exact Or.inr (cv.openSegment_interior_self_subset_interior hx (sub hy) hz)
    · exact Or.inr (cv.interior.openSegment_subset hx hy hz)
  have hull := convexHull_min (union_subset_union (Subset.refl A) b) mix
  apply Subset.antisymm _ (subset_inter (subset_union_left.trans (subset_convexHull _ _)) a)
  intro x hx
  exact (hull hx.1).resolve_right hx.2.2

theorem band_frontier (b : Bool) (k : Fin 4) :
    band b k ∩ frontier roof =
      if k = 0 then base else if k = 3 then Aperture.cap exitTri else ∅ := by
  by_cases lo : k = 0
  · subst k
    rw [if_pos rfl,band_hull]
    have a : plate b 0 ⊆ frontier roof := (plate_zero b).subset.trans base_frontier
    exact (boundary_join roof_compact.isClosed roof_convex (plate_convex b 0) a
      (plate_interior b 1 (by decide) (by decide))).trans (plate_zero b)
  rw [if_neg lo]
  by_cases hi : k = 3
  · subst k
    rw [if_pos rfl,band_hull,union_comm]
    have a : plate b 4 ⊆ frontier roof := (plate_last b).subset.trans aperture_frontier
    exact (boundary_join roof_compact.isClosed roof_convex (plate_convex b 4) a
      (plate_interior b 3 (by decide) (by decide))).trans (plate_last b)
  rw [if_neg hi]
  exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr
    (fun _ hz hf => hf.2 (band_interior b k lo hi hz)))

#print axioms inside_real
#print axioms layer_interior
#print axioms plate_interior
#print axioms plate_sub
#print axioms band_sub
#print axioms band_interior
#print axioms boundary_join
#print axioms band_frontier

end PolyHex.Turns
