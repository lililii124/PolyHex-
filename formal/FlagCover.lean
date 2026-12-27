import HullVertices

/-!
# Coverage by convex hulls of descending flags

At each step the ray from the center through a noncentral point ends on
a smaller face. At least one plane which did not contain the old face
contains the smaller face. This gives a finite decreasing induction parameter.
-/

namespace PolyHex.FlagCover
open Cubical Set PlaneCut HullVertices
noncomputable section

variable {I : Type} (L : I → X →ₗ[ℝ] ℝ) (d : I → ℝ) (s : I → Bool)
variable {E : Set X} {x c : X}

/-- Compactness on the line suffices. One nonconstant coordinate recovers
    the line parameter continuously. -/
theorem last_point (hc : IsCompact E) (hx : x ∈ E) (ne : x ≠ c) :
    ∃ y ∈ E, x ∈ segment ℝ c y ∧ ∀ t : ℝ, 0 < t → y + t • (y-c) ∉ E := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  let f := fun r : ℝ => c + r • (x-c)
  let g := fun u : X => (u i - c i) / (x i - c i)
  have fcont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have gcont : Continuous g := ((continuous_apply i).sub continuous_const).div_const _
  have retract (r : ℝ) : g (f r) = r := by
    change (c i + r * (x i - c i) - c i) / (x i - c i) = r
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hi)]
  have one : f 1 = x := by simp [f]
  have gx : g x = 1 := one ▸ retract 1
  let D := E ∩ {u : X | f (g u) = u}
  have compact : IsCompact D := hc.inter_right (isClosed_eq (fcont.comp gcont) continuous_id)
  have inD : x ∈ D := ⟨hx, by change f (g x) = x; rw [gx, one]⟩
  obtain ⟨y, hy, max⟩ := compact.exists_isMaxOn ⟨x,inD⟩ gcont.continuousOn
  have lower : 1 ≤ g y := gx ▸ max inD
  have pos := lt_of_lt_of_le zero_lt_one lower
  have fy : f (g y) = y := hy.2
  refine ⟨y, hy.1, ?_, ?_⟩
  · rw [segment_eq_image]
    refine ⟨1 / g y, ⟨(div_pos one_pos pos).le, (div_le_one pos).mpr lower⟩, ?_⟩
    have combine (r : ℝ) (hr : 0 < r) : (1 - 1 / r) • c + (1 / r) • f r = x := by
      funext j
      simp only [f, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hr.ne']
      ring
    have result := combine (g y) pos
    rw [fy] at result
    exact result
  · intro t ht step
    have more : f (g y + t * g y) = y + t • (y-c) := by
      have aux (r : ℝ) : f (r + t*r) = f r + t • (f r - c) := by
        funext j
        simp only [f, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [aux, fy]
    have beyond : f (g y + t * g y) ∈ D :=
      ⟨more.symm ▸ step, by change f (g (f _)) = _; rw [retract]⟩
    have bound : g (f (g y + t * g y)) ≤ g y := max beyond
    rw [retract] at bound
    exact (lt_add_of_pos_right (g y) (mul_pos ht pos)).not_le bound

/-- An endpoint cannot share every one of its tight constraints with c. -/
theorem next_plane [Fintype I] (hc : IsCompact E) (ex : IsExtreme ℝ (cell L d s) E)
    (hcE : c ∈ E) (hx : x ∈ E) (ne : x ≠ c) :
    ∃ i, L i c ≠ d i ∧ ∃ y ∈ E, L i y = d i ∧ x ∈ segment ℝ c y := by
  obtain ⟨y,hy,seg,stop⟩ := last_point hc hx ne
  have newPlane : ¬ tight L d y ⊆ tight L d c := by
    intro sub
    obtain ⟨t,pos,step⟩ := extend_at L d (ex.1 hy) sub
    exact stop t pos (ex.2 (ex.1 hcE) step hy (extend_segment y c pos)).2
  obtain ⟨i, onY, offC⟩ := Set.not_subset.mp newPlane
  exact ⟨i,offC,y,hy,onY,seg⟩

/-- Planes not identically tight on E. -/
def free [Fintype I] (E : Set X) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃ x ∈ E, L i x ≠ d i)

theorem free_mem [Fintype I] (i : I) : i ∈ free L d E ↔ ∃ x ∈ E, L i x ≠ d i := by
  classical
  simp [free]

theorem decrease [Fintype I] (hc : c ∈ E) {i : I} (off : L i c ≠ d i) :
    (free L d (E ∩ {y | L i y = d i})).card < (free L d E).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    obtain ⟨u, hu, diff⟩ := (free_mem L d j).mp hj
    exact (free_mem L d j).mpr ⟨u, hu.1, diff⟩
  · intro sub
    obtain ⟨u, hu, diff⟩ := (free_mem L d i).mp (sub ((free_mem L d i).mpr ⟨c,hc,off⟩))
    exact diff hu.2

/-- Lift a flag of a strict face and prepend the ambient face. -/
theorem prepend {n : ℕ} {A : Fin n → Set X} {F : Set X}
    (flag : Flag F A) (cv : Convex ℝ E) (ne : E.Nonempty)
    (ex : IsExtreme ℝ E F) (sub : F ⊂ E) :
    Flag E (Fin.cons E A : Fin (n+1) → Set X) := by
  have lifted : Flag E A :=
    ⟨flag.nonempty, flag.convex, fun i => ex.trans (flag.extreme i), flag.strict⟩
  apply lifted.prepend ne cv
  intro i
  exact ⟨(flag.extreme i).1.trans sub.1,
    fun back => sub.2 (back.trans (flag.extreme i).1)⟩

theorem prepend_hull {n : ℕ} {A : Fin n → Set X} {y : X}
    (hy : y ∈ convexHull ℝ (range (center ∘ A))) (seg : x ∈ segment ℝ (center E) y) :
    x ∈ convexHull ℝ (range (center ∘ (Fin.cons E A : Fin (n+1) → Set X))) := by
  rw [Set.range_comp, Fin.range_cons, Set.image_insert_eq, ← Set.range_comp]
  have sub := convexHull_mono (𝕜 := ℝ) (Set.subset_insert (center E) (range (center ∘ A)))
  exact (convex_convexHull ℝ _).segment_subset
    (subset_convexHull ℝ _ (Set.mem_insert _ _)) (sub hy) seg

theorem singleton_flag (cv : Convex ℝ E) (ne : E.Nonempty) :
    Flag E (fun _ : Fin 1 => E) :=
  ⟨fun _ => ne, fun _ => cv, fun _ => IsExtreme.rfl, by intro i j lt; omega⟩

/-- The proof works in every compact convex face, even if it is lower
    dimensional. The returned chain starts at the given face. -/
theorem cover_face [Fintype I] (hc : IsCompact E) (cv : Convex ℝ E)
    (ex : IsExtreme ℝ (cell L d s) E) (hx : x ∈ E) :
    ∃ n : ℕ, ∃ A : Fin (n+1) → Set X,
      Flag E A ∧ A 0 = E ∧ x ∈ convexHull ℝ (range (center ∘ A)) := by
  generalize step : (free L d E).card = m
  induction m using Nat.strong_induction_on generalizing E x with
  | h m ih =>
    have ne : E.Nonempty := ⟨x,hx⟩
    by_cases central : x = center E
    · refine ⟨0, fun _ => E, singleton_flag cv ne, rfl, subset_convexHull ℝ _ ?_⟩
      exact ⟨0,central.symm⟩
    have fin := (finite_extreme L d s).subset ex.extremePoints_subset_extremePoints
    have cE := center_mem hc cv fin ne
    obtain ⟨i, diff, y, hy, atY, seg⟩ := next_plane L d s hc ex cE hx central
    let F := E ∩ {z | L i z = d i}
    have hyF : y ∈ F := ⟨hy,atY⟩
    have strictSub : F ⊂ E :=
      ⟨Set.inter_subset_left, fun back => diff (back cE).2⟩
    have cpt : IsCompact F := hc.inter_right (isClosed_eq (linear_continuous _) continuous_const)
    have conv : Convex ℝ F := cv.inter (convex_hyperplane (L i).isLinear _)
    have face : IsExtreme ℝ (cell L d s) F := by
      have h := ex.inter (cell_extreme L d s i)
      rw [← Set.inter_assoc, Set.inter_eq_left.mpr ex.1] at h
      exact h
    have smaller : (free L d F).card < m := (decrease L d cE diff).trans_eq step
    obtain ⟨n,A,flag,_,inHull⟩ := ih _ smaller cpt conv face hyF rfl
    exact ⟨n+1, Fin.cons E A, prepend flag cv ne (face.mono ex.1 strictSub.1) strictSub,
      rfl, prepend_hull inHull seg⟩

theorem cover [Fintype I] (hc : IsCompact (cell L d s)) {x : X} (hx : x ∈ cell L d s) :
    ∃ n : ℕ, ∃ A : Fin (n+1) → Set X, Flag (cell L d s) A ∧
      A 0 = cell L d s ∧ x ∈ convexHull ℝ (range (center ∘ A)) :=
  cover_face L d s hc (cell_convex L d s) IsExtreme.rfl hx

theorem bounded_cover [Fintype I] (hb : Bornology.IsBounded (cell L d s))
    {x : X} (hx : x ∈ cell L d s) :
    ∃ n : ℕ, ∃ A : Fin (n+1) → Set X, Flag (cell L d s) A ∧
      A 0 = cell L d s ∧ x ∈ convexHull ℝ (range (center ∘ A)) :=
  cover L d s (Metric.isCompact_iff_isClosed_bounded.mpr ⟨cell_closed L d s,hb⟩) hx

#print axioms last_point
#print axioms next_plane
#print axioms decrease
#print axioms prepend
#print axioms prepend_hull
#print axioms cover_face
#print axioms cover
#print axioms bounded_cover

end
end PolyHex.FlagCover
