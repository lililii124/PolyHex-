import CubePosetWalk

/-!
# Strict supporting planes from the cube graph and face walk

At a corner, expose the three incident edges. A linear combination
of the three functionals vanishes on two edge directions and is
positive on the third. The neighbor criterion makes the combination
supporting, and its contact face fixes exactly one coordinate.
-/
namespace PolyHex.Cubical.HexCell
open Set
open CubeExample (coords axis high)
open HexSupport (flip On Planes)

variable (c : HexCell)

private theorem edge_normal (u : Corner) (i : Fin 3) :
    ∃ L : X →ₗ[ℝ] ℝ, L (c.corner (flip u i) - c.corner u) = 0 ∧
      ∀ j, j ≠ i → 0 < L (c.corner (flip u j) - c.corner u) := by
  have adj := (by decide : ∀ x k, Adj x (flip x k)) u i
  have edge := ((c.edges _ _).mp adj).2
  obtain ⟨L,flat,pos⟩ := c.expose_at (convex_segment _ _) edge
    (u := u) (left_mem_segment ℝ _ _)
  refine ⟨L,flat _ (right_mem_segment _ _ _),fun j ne => pos _ ?_⟩
  intro hs
  have h := (mem_extremePoints_iff_forall_segment.mp (c.extreme (flip u j))).2
    (c.corner u) (c.inside _) (c.corner (flip u i)) (c.inside _) hs
  exact (by decide : ∀ (x : Corner) i j, j ≠ i →
    ¬ (x = flip x j ∨ flip x i = flip x j)) u i j ne
    (h.imp (fun e => c.injective e) (fun e => c.injective e))

private theorem wall_normal (u : Corner) (i : Fin 3) :
    ∃ L : X →ₗ[ℝ] ℝ, 0 < L (c.corner (flip u i) - c.corner u) ∧
      ∀ j, j ≠ i → L (c.corner (flip u j) - c.corner u) = 0 := by
  obtain ⟨a,b,ai,bi,ba,cover⟩ := (by decide :
    ∀ i : Fin 3, ∃ a b, a ≠ i ∧ b ≠ i ∧ b ≠ a ∧
      ∀ j : Fin 3, j = i ∨ j = a ∨ j = b) i
  obtain ⟨A,za,pa⟩ := c.edge_normal u a
  obtain ⟨B,zb,pb⟩ := c.edge_normal u b
  obtain ⟨I,zi,pi⟩ := c.edge_normal u i
  let d := fun j => c.corner (flip u j) - c.corner u
  let r := I (d b) / A (d b)
  let s := I (d a) / B (d a)
  have rx : r * A (d b) = I (d b) := div_mul_cancel₀ _ (pa b ba).ne'
  have sy : s * B (d a) = I (d a) := div_mul_cancel₀ _ (pb a ba.symm).ne'
  refine ⟨r • A + s • B - I,?_,?_⟩
  · change 0 < r * A (d i) + s * B (d i) - I (d i)
    rw [show I (d i) = 0 from zi,sub_zero]
    exact add_pos (mul_pos (div_pos (pi b bi) (pa b ba)) (pa i ai.symm))
      (mul_pos (div_pos (pi a ai) (pb a ba.symm)) (pb i bi.symm))
  · intro j ne
    change r * A (d j) + s * B (d j) - I (d j) = 0
    rcases (cover j).resolve_left ne with h|h
    · rw [h,show A (d a) = 0 from za,mul_zero,zero_add,sy,sub_self]
    · rw [h,show B (d b) = 0 from zb,mul_zero,add_zero,rx,sub_self]

theorem wall_face (u : Corner) (i : Fin 3) :
    ∃ S, Convex ℝ S ∧ IsExtreme ℝ c.body S ∧
      ∀ v, c.corner v ∈ S ↔ coords v i = coords u i := by
  obtain ⟨L,pos,zero⟩ := c.wall_normal u i
  have near (j : Fin 3) : 0 ≤ L (c.corner (flip u j) - c.corner u) := by
    by_cases h : j = i
    · exact h.symm ▸ pos.le
    · exact (zero j h).ge
  obtain ⟨S,cv,ex,hit⟩ := c.contact_face u L (c.min_of_neighbors u L near)
  obtain ⟨D,prod⟩ := c.face_subcube cv ex
  have atU := (prod u).mp ((hit u).mpr (by simp))
  have changed : ∀ x y j, coords y j ≠ coords x j →
      coords (flip x j) j = coords y j := by decide
  have fixed : ∀ x i j, j ≠ i → coords (flip x i) j = coords x j := by decide
  refine ⟨S,cv,ex,fun v => ⟨?_,?_⟩⟩
  · intro hv
    by_contra ne
    apply pos.ne'
    apply (hit _).mp
    apply (prod _).mpr
    intro j
    by_cases eq : j = i
    · rw [eq,changed u v i ne]
      exact (prod v).mp hv i
    · rw [fixed u i j eq]
      exact atU j
  · intro hv
    apply (prod _).mpr
    intro j
    by_cases eq : coords v j = coords u j
    · rw [eq]
      exact atU j
    · have ne : j ≠ i := fun ji => eq (ji.symm ▸ hv)
      rw [← changed u v j eq]
      exact (prod _).mp ((hit _).mpr (zero j ne)) j

theorem exists_planes : Nonempty (Planes c.corner) := by
  have sep (f : Fin 6) : ∃ (L : X →ₗ[ℝ] ℝ) (d : ℝ),
      (∀ v, On f v → L (c.corner v) = d) ∧ ∀ v, ¬ On f v → d < L (c.corner v) := by
    obtain ⟨u,hu⟩ := (by decide : ∀ g, ∃ x, On g x) f
    obtain ⟨S,cv,ex,hit⟩ := c.wall_face u (axis f)
    unfold On at hu ⊢
    rw [hu] at hit
    obtain ⟨L,flat,pos⟩ := c.expose_at cv ex ((hit u).mpr hu)
    refine ⟨L,L (c.corner u),fun v hv => ?_,fun v hv => ?_⟩
    · exact sub_eq_zero.mp ((map_sub L _ _) ▸ flat v ((hit v).mpr hv))
    · exact sub_pos.mp ((map_sub L _ _) ▸ pos v (fun h => hv ((hit v).mp h)))
  choose L d flat pos using sep
  exact ⟨⟨L,d,flat,pos⟩⟩

#print axioms wall_face
#print axioms exists_planes
end PolyHex.Cubical.HexCell
