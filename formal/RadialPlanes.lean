import TrianglePlanes
import HexCertificate

/-!
# Six supporting planes of a radial frustum

The four segments from a common center can be cut at different fractions.
For each lateral plane a barycentric coordinate vanishes at the center and
the ends of an outer edge. The crossing of the two diagonals puts the two
other outer vertices strictly on its positive side.
-/
namespace PolyHex.Radial
open Set Cubical Prescribed HexSupport

noncomputable def q (g : Quad) (p : X) (t : Fin 4 → ℝ) (i : Fin 4) : X :=
  p + t i • (g.v i - p)

private theorem outside_span {v : Fin 3 → X} {p : X} {a : ℝ} (L : X →ₗ[ℝ] ℝ)
    (flat : ∀ i, L (v i) = a) (away : L p < a) : p ∉ affineSpan ℝ (range v) := by
  intro h
  obtain ⟨s,w,hw,hp⟩ := (mem_affineSpan_iff_eq_affineCombination ℝ X).mp h
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hp
  apply away.ne
  rw [hp,map_sum]
  simp_rw [map_smul,smul_eq_mul,flat]
  rw [← Finset.sum_mul,hw,one_mul]

private theorem segment_sign {x y z : X} {d : ℝ} (M : X →ₗ[ℝ] ℝ)
    (hx : M x = d) (hz : z ∈ openSegment ℝ x y) :
    d < M z ↔ d < M y := by
  obtain ⟨a,b,_,hb,ab,rfl⟩ := hz
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hx]
  have e : a*d + b*d = d := by rw [← add_mul,ab,one_mul]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ hb.le
    linarith only [h,e]
  · intro h
    linarith only [e,mul_lt_mul_of_pos_left h hb]

theorem edge_plane (g : Quad) (p : X) (L : X →ₗ[ℝ] ℝ) {a : ℝ}
    (outer : ∀ j, L (g.v j) = a) (hp : L p < a) (i : Fin 4) :
    ∃ M : X →ₗ[ℝ] ℝ, (∀ j, j = i ∨ j = i+1 → M (g.v j) = M p) ∧
      ∀ j, ¬ (j = i ∨ j = i+1) → M p < M (g.v j) := by
  let v : Fin 3 → X := ![g.v i,g.v (i+1),g.v (i+2)]
  have distinct := (by decide : ∀ j : Fin 4,
    j ≠ j+1 ∧ j+1 ≠ j+2 ∧ j+2 ≠ j) i
  have tri : AffineIndependent ℝ v :=
    g.three i (i+1) (i+2) distinct.1 distinct.2.1 distinct.2.2
  have flat (j) : L (v j) = a := by fin_cases j <;> exact outer _
  let w : Fin 4 → X := Fin.cons p v
  have ind : AffineIndependent ℝ w :=
    ConeSimplex.independent_cons_of_not_mem tri (outside_span L flat hp)
  let M := TrianglePlanes.L ind 3
  let d := TrianglePlanes.d ind 3
  have value (j : Fin 4) : M (w j) - d = if j = 3 then 1 else 0 :=
    (TrianglePlanes.equation ind (w j) 3).trans (TrianglePlanes.bary_vertex ind j 3)
  have center : M p = d := sub_eq_zero.mp (value 0)
  have left : M (g.v i) = d := sub_eq_zero.mp (value 1)
  have right : M (g.v (i+1)) = d := sub_eq_zero.mp (value 2)
  have third : d < M (g.v (i+2)) := by
    rw [← sub_pos,show M (g.v (i+2)) - d = 1 from value 3]
    exact zero_lt_one
  obtain ⟨z,z₀,z₁⟩ := g.diagonals
  have across (j : Fin 4) : z ∈ openSegment ℝ (g.v j) (g.v (j+2)) := by
    fin_cases j
    · exact z₀
    · exact z₁
    · rw [openSegment_symm]; exact z₀
    · rw [openSegment_symm]; exact z₁
  have fourth := (segment_sign M right (across (i+1))).mp
    ((segment_sign M left (across i)).mpr third)
  refine ⟨M,?_,?_⟩
  · rintro j (rfl|rfl)
    · exact left.trans center.symm
    · exact right.trans center.symm
  · intro j h
    rw [center]
    rcases (by decide : ∀ i j : Fin 4, ¬ (j = i ∨ j = i+1) →
      j = i+2 ∨ j = i+1+2) i j h with rfl|rfl
    · exact third
    · exact fourth

theorem q_eval (g : Quad) (p : X) (t : Fin 4 → ℝ) (M : X →ₗ[ℝ] ℝ) (i : Fin 4) :
    M (q g p t i) = M p + t i * (M (g.v i) - M p) := by
  rw [q,map_add,map_smul,map_sub,smul_eq_mul]

theorem outer_strict (g : Quad) (p : X) (t : Fin 4 → ℝ) (hi : ∀ i, t i < 1)
    (L : X →ₗ[ℝ] ℝ) {a : ℝ} (outer : ∀ i, L (g.v i) = a) (hp : L p < a)
    (i : Fin 4) : L (q g p t i) < a := by
  rw [q_eval,outer]
  linarith only [mul_lt_mul_of_pos_right (hi i) (sub_pos.mpr hp)]

theorem inner_strict (g : Quad) (p : X) (t : Fin 4 → ℝ)
    (lo : ∀ i, 0 < t i) (hi : ∀ i, t i < 1)
    (D : X →ₗ[ℝ] ℝ) {b : ℝ} (inner : ∀ i, D (q g p t i) = b) (hd : D p < b)
    (i : Fin 4) : b < D (g.v i) := by
  have eq := inner i
  rw [q_eval] at eq
  have pos : 0 < D (g.v i) - D p := by
    apply (mul_pos_iff_of_pos_left (lo i)).mp
    linarith only [eq,hd]
  linarith only [eq,mul_lt_mul_of_pos_right (hi i) pos]

private theorem lateral_index : ∀ f : Fin 6, f ≠ 4 → f ≠ 5 →
    ∃ i : Fin 4, ∀ u : Corner, On f u ↔ index u = i ∨ index u = i+1 := by
  decide

theorem planes (g : Quad) (p : X) (t : Fin 4 → ℝ)
    (lo : ∀ i, 0 < t i) (hi : ∀ i, t i < 1)
    (L D : X →ₗ[ℝ] ℝ) {a b : ℝ} (outer : ∀ i, L (g.v i) = a) (hp : L p < a)
    (inner : ∀ i, D (q g p t i) = b) (hd : D p < b) :
    Nonempty (Planes (stack g.v (q g p t))) := by
  have row (f : Fin 6) : ∃ M : X →ₗ[ℝ] ℝ, ∃ c : ℝ,
      (∀ u, On f u → M (stack g.v (q g p t) u) = c) ∧
      (∀ u, ¬ On f u → c < M (stack g.v (q g p t) u)) := by
    by_cases base : f = 4
    · subst f
      refine ⟨-L,-a,?_,?_⟩
      · intro u h
        rw [stack,if_neg ((by decide : ∀ u : Corner, On 4 u → u.2.2 ≠ true) u h)]
        exact congrArg Neg.neg (outer _)
      · intro u h
        rw [stack,if_pos ((by decide : ∀ u : Corner, ¬ On 4 u → u.2.2 = true) u h)]
        exact neg_lt_neg (outer_strict g p t hi L outer hp _)
    by_cases top : f = 5
    · subst f
      refine ⟨D,b,?_,?_⟩
      · intro u h
        rw [stack,if_pos ((by decide : ∀ u : Corner, On 5 u → u.2.2 = true) u h)]
        exact inner _
      · intro u h
        rw [stack,if_neg ((by decide : ∀ u : Corner, ¬ On 5 u → u.2.2 ≠ true) u h)]
        exact inner_strict g p t lo hi D inner hd _
    obtain ⟨i,shape⟩ := lateral_index f base top
    obtain ⟨M,onEdge,offEdge⟩ := edge_plane g p L outer hp i
    refine ⟨M,M p,?_,?_⟩
    · intro u h
      have eq := onEdge _ ((shape u).mp h)
      rw [stack]
      split
      · rw [q_eval,eq,sub_self,mul_zero,add_zero]
      · exact eq
    · intro u h
      have pos := offEdge _ (fun onEdge => h ((shape u).mpr onEdge))
      rw [stack]
      split
      · rw [q_eval]
        exact lt_add_of_pos_right _ (mul_pos (lo _) (sub_pos.mpr pos))
      · exact pos
  choose M c eq pos using row
  exact ⟨⟨M,c,eq,pos⟩⟩

#print axioms q
#print axioms edge_plane
#print axioms q_eval
#print axioms outer_strict
#print axioms inner_strict
#print axioms planes
end PolyHex.Radial
