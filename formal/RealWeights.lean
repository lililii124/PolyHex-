import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Weights
import Projective

/-!
# Positive real exchange weights and projective synchronization

The local algebra is instantiated on the subtype of strictly positive reals.
The projective calculations use ordinary linear maps on four real coordinates.
The normed-space import supplies the underlying real module instances.
-/

noncomputable section
namespace PolyHex.RealWeights

abbrev Positive := { x : ℝ // 0 < x }

def arithmetic : Weights.Arithmetic Positive where
  one := ⟨1, one_pos⟩
  mul := fun x y => ⟨x.val * y.val, mul_pos x.property y.property⟩
  div := fun x y => ⟨x.val / y.val, div_pos x.property y.property⟩
  one_mul := fun x => Subtype.ext (one_mul x.val)
  comm := fun x y => Subtype.ext (mul_comm x.val y.val)
  assoc := fun x y z => Subtype.ext (mul_assoc x.val y.val z.val)
  cancel := by
    intro c x y h
    apply Subtype.ext
    apply mul_right_cancel₀ (ne_of_gt c.property)
    exact congrArg Subtype.val h
  div_mul := fun x y => Subtype.ext (div_mul_cancel₀ x.val (ne_of_gt y.property))

/-- One of the two possible equalities of real ratios. -/
def ratio (w h : Weights.Pair Positive) : Prop :=
  h.a.val / w.a.val = h.b.val / w.b.val

def exchange (p : Weights.Piece Positive) : Prop :=
  ratio p.g p.overE ∨ ratio p.e p.overG

theorem ratio_iff (w h : Weights.Pair Positive) :
    Weights.Exchange arithmetic w h ↔ ratio w h :=
  ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext eq⟩

theorem exchange_iff (p : Weights.Piece Positive) :
    Weights.Admits arithmetic p ↔ exchange p :=
  or_congr (ratio_iff _ _) (ratio_iff _ _)

theorem real_exchanges {cells : List (Weights.Piece Positive)}
    (hall : Weights.AllAdmit arithmetic cells) :
    ∀ p ∈ cells, exchange p := by
  induction cells with
  | nil =>
    intro p hp
    cases hp
  | cons c cells ih =>
    change Weights.Admits arithmetic c ∧ Weights.AllAdmit arithmetic cells at hall
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hm
    · exact (exchange_iff _).mp hall.1
    · exact ih hall.2 p hm

theorem complete31 (p : Weights.Data31 Positive) :
    let cells := Weights.pieces31 arithmetic p
    cells.length = 3 ∧ (∀ t ∈ cells, exchange t) ∧ Weights.Trace31 p cells :=
  ⟨(Weights.complete31 arithmetic p).1,
   real_exchanges (Weights.complete31 arithmetic p).2, Weights.trace31 arithmetic p⟩

theorem complete40 (p : Weights.Data40 Positive) (a b c : Positive) :
    let plan := Weights.plan40 p a b c
    let cells := Weights.pieces40 arithmetic plan
    cells.length = 9 ∧ (∀ t ∈ cells, exchange t) ∧
    Weights.Trace40 p plan ∧
    Weights.Trace31 plan.e01 (Weights.pieces31 arithmetic plan.e01) ∧
    Weights.Trace31 plan.e02 (Weights.pieces31 arithmetic plan.e02) ∧
    Weights.Trace31 plan.e12 (Weights.pieces31 arithmetic plan.e12) :=
  ⟨(Weights.complete40 arithmetic p a b c).1,
   real_exchanges (Weights.complete40 arithmetic p a b c).2,
   Weights.trace40 arithmetic p a b c⟩

theorem complete22 (p : Weights.Piece Positive) (h₀ h₁ : Weights.Pair Positive)
    (fan : Weights.Triangle Positive) :
    let plan := Weights.plan22 arithmetic p h₀ h₁ fan
    let cells := Weights.pieces22 arithmetic plan
    cells.length = 8 ∧ (∀ t ∈ cells, exchange t) ∧
    Weights.Trace22 p plan ∧
    Weights.Trace31 plan.side0 (Weights.pieces31 arithmetic plan.side0) ∧
    Weights.Trace31 plan.side1 (Weights.pieces31 arithmetic plan.side1) :=
  ⟨(Weights.complete22 arithmetic p h₀ h₁ fan).1,
   real_exchanges (Weights.complete22 arithmetic p h₀ h₁ fan).2,
   Weights.trace22 arithmetic p h₀ h₁ fan⟩

/- Homogeneous vectors in dimension four, dehomogenized into dimension three. -/

abbrev HPoint := Fin 4 → ℝ
abbrev Point := Fin 3 → ℝ
abbrev MatrixMap := HPoint →ₗ[ℝ] HPoint

def scalars : Projective.Scalars ℝ where
  mul := (· * ·)
  div := (· / ·)
  pos := (0 < ·)
  assoc := mul_assoc
  comm := mul_comm
  product := mul_pos
  quotient := div_pos
  div_mul := fun a _ hb => div_mul_cancel₀ a (ne_of_gt hb)
  cancel := fun {_ _ _} hd => mul_right_cancel₀ (ne_of_gt hd)

def space : Projective.Space scalars HPoint where
  zero := 0
  add := (· + ·)
  scale := fun k x => k • x
  add_zero := add_zero
  scale_zero := fun k => smul_zero k
  scale_add := fun k x y => smul_add k x y
  compose := fun a b x => smul_smul a b x

def linear (A : MatrixMap) : Projective.Linear space where
  map := A
  map_zero := A.map_zero
  map_add := A.map_add
  map_scale := A.map_smul

def chart : Projective.Chart space (Fin 3) where
  last := fun x => x 3
  coord := fun x j => x j.castSucc
  last_scale := fun _ _ => rfl
  coord_scale := fun _ _ _ => rfl
  add_positive := fun {_ _} hx hy => add_pos hx hy

def lift (x : Point) : HPoint := Fin.snoc (α := fun _ : Fin 4 => ℝ) x 1
def project (x : HPoint) : Point := fun j => x j.castSucc / x 3
def denominator (A : MatrixMap) (x : Point) : ℝ := A (lift x) 3
def image (A : MatrixMap) (x : Point) : Point := project (A (lift x))

theorem lift_last (x : Point) : lift x 3 = 1 :=
  Fin.snoc_last (α := fun _ : Fin 4 => ℝ) 1 x

theorem lift_coord (x : Point) (j : Fin 3) : lift x j.castSucc = x j :=
  Fin.snoc_castSucc (α := fun _ : Fin 4 => ℝ) 1 x j

/-- The homogeneous vertex equation follows from the actual affine image. -/
theorem lift_project (x : HPoint) (hx : 0 < x 3) :
    x = x 3 • lift (project x) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change x 3 = x 3 * lift (project x) 3
    rw [lift_last, mul_one]
  · change x j.castSucc = x 3 * lift (project x) j.castSucc
    rw [lift_coord]
    exact (mul_div_cancel₀ _ (ne_of_gt hx)).symm

theorem vertex_image (A : MatrixMap) {x y : Point} (hd : 0 < denominator A x)
    (h : image A x = y) : A (lift x) = denominator A x • lift y := by
  rw [← h]
  exact lift_project _ hd

theorem lift_of_projection (x : HPoint) (hx : 0 < x 3) :
    lift (project x) = (x 3)⁻¹ • x := by
  calc
    lift (project x) = ((x 3)⁻¹ * x 3) • lift (project x) := by
      rw [inv_mul_cancel₀ (ne_of_gt hx), one_smul]
    _ = (x 3)⁻¹ • x := by rw [mul_smul, ← lift_project x hx]

variable {I : Type*}

/-- The ordinary affine formula, evaluated component by component.
    The coefficients b may vanish, as at boundary points of a triangle. -/
def weightedPoint (v : I → Point) (b w : I → ℝ) (indices : List I) : Point :=
  fun j => (indices.map (fun i => w i * b i * v i j)).sum /
    (indices.map (fun i => w i * b i)).sum

def raw (v : I → Point) (b w : I → ℝ) (indices : List I) : HPoint :=
  Projective.weighted space (fun i => lift (v i)) b w indices

def referenceWeights (A : MatrixMap) (u : I → Point) (w : I → ℝ) (c : ℝ) : I → ℝ :=
  fun i => c * w i / denominator A (u i)

theorem raw_last (v : I → Point) (b w : I → ℝ) (indices : List I) :
    raw v b w indices 3 = (indices.map (fun i => w i * b i)).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.map_cons, List.sum_cons]
    change w i * b i * lift (v i) 3 + raw v b w indices 3 = _
    rw [lift_last, mul_one, ih]

theorem raw_coord (v : I → Point) (b w : I → ℝ) (indices : List I) (j : Fin 3) :
    raw v b w indices j.castSucc = (indices.map (fun i => w i * b i * v i j)).sum := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    rw [List.map_cons, List.sum_cons]
    change w i * b i * lift (v i) j.castSucc + raw v b w indices j.castSucc = _
    rw [lift_coord, ih]

theorem project_raw (v : I → Point) (b w : I → ℝ) (indices : List I) :
    project (raw v b w indices) = weightedPoint v b w indices := by
  funext j
  unfold project weightedPoint
  rw [raw_coord, raw_last]

private theorem positive_sum {xs : List ℝ} {x : ℝ} (hx : 0 < x)
    (nonneg : ∀ t ∈ xs, 0 ≤ t) (mem : x ∈ xs) : 0 < xs.sum := by
  induction xs with
  | nil => cases mem
  | cons a xs ih =>
    rw [List.sum_cons]
    have tail : ∀ t ∈ xs, 0 ≤ t := fun t ht => nonneg t (List.mem_cons_of_mem a ht)
    rcases List.mem_cons.mp mem with eq | hm
    · exact add_pos_of_pos_of_nonneg (eq ▸ hx) (List.sum_nonneg tail)
    · exact add_pos_of_nonneg_of_pos (nonneg a (List.mem_cons_self a xs)) (ih tail hm)

theorem raw_positive (v : I → Point) {b w : I → ℝ} {indices : List I}
    (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (active : ∃ i ∈ indices, 0 < b i) :
    0 < raw v b w indices 3 := by
  rw [raw_last]
  obtain ⟨i, mem, pos⟩ := active
  refine positive_sum (mul_pos (hw i) pos) ?_ (List.mem_map_of_mem _ mem)
  intro t ht
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
  exact mul_nonneg (hw j).le (hb j)

/-- A pointwise equality of affine vertex images suffices for the weighted
    homogeneous identity. The map need not be invertible away from this list. -/
theorem raw_transport (A : MatrixMap) (u v : I → Point) (b w : I → ℝ)
    (c : ℝ) (indices : List I)
    (hd : ∀ i, 0 < denominator A (u i)) (maps : ∀ i, image A (u i) = v i) :
    A (raw u b (referenceWeights A u w c) indices) = c • raw v b w indices :=
  Projective.transport (linear A) (u := fun i => lift (u i)) (v := fun i => lift (v i))
    (d := fun i => denominator A (u i)) (fun i => vertex_image A (hd i) (maps i))
    hd b w c indices

/-- After the source point is normalized in actual affine coordinates, its
    projective image has positive denominator and the desired weighted value. -/
theorem transport_point (A : MatrixMap) (u v : I → Point) (b w : I → ℝ)
    (c : ℝ) (indices : List I) (hd : ∀ i, 0 < denominator A (u i))
    (maps : ∀ i, image A (u i) = v i) (hw : ∀ i, 0 < w i)
    (hb : ∀ i, 0 ≤ b i) (active : ∃ i ∈ indices, 0 < b i) (hc : 0 < c) :
    let point := weightedPoint u b (referenceWeights A u w c) indices
    0 < denominator A point ∧ image A point = weightedPoint v b w indices := by
  have hr : ∀ i, 0 < referenceWeights A u w c i :=
    fun i => div_pos (mul_pos hc (hw i)) (hd i)
  have hu := raw_positive u hr hb active
  have hv := raw_positive v hw hb active
  let k := (raw u b (referenceWeights A u w c) indices 3)⁻¹ * c
  have hk : 0 < k := mul_pos (inv_pos.mpr hu) hc
  have lifted : A (lift (weightedPoint u b (referenceWeights A u w c) indices)) =
      k • raw v b w indices := by
    rw [← project_raw, lift_of_projection _ hu, A.map_smul, raw_transport A u v b w c indices hd maps]
    exact smul_smul _ _ _
  constructor
  · unfold denominator
    rw [lifted]
    exact mul_pos hk hv
  · unfold image
    rw [lifted, ← project_raw v]
    funext j
    exact Projective.normalize_scale chart (c := k) (x := raw v b w indices) hk hv j

/-- Two independently rescaled reference charts agree as points of real
    three-space whenever their corresponding vertices have the same images. -/
theorem synchronized (A B : MatrixMap) (u r : I → Point) (b w : I → ℝ)
    (c₁ c₂ : ℝ) (indices : List I)
    (ha : ∀ i, 0 < denominator A (u i)) (hr : ∀ i, 0 < denominator B (r i))
    (agree : ∀ i, image A (u i) = image B (r i))
    (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (active : ∃ i ∈ indices, 0 < b i)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    image A (weightedPoint u b (referenceWeights A u w c₁) indices) =
    image B (weightedPoint r b (referenceWeights B r w c₂) indices) := by
  let v := fun i => image B (r i)
  have left := transport_point A u v b w c₁ indices ha agree hw hb active hc₁
  have right := transport_point B r v b w c₂ indices hr (fun _ => rfl) hw hb active hc₂
  exact left.2.trans right.2.symm

/-- Reversing a common face, or any other reordering of its indexed vertices,
    changes neither the numerator nor the denominator. -/
theorem weighted_permutation (v : I → Point) (b w : I → ℝ) {xs ys : List I}
    (perm : xs.Perm ys) : weightedPoint v b w xs = weightedPoint v b w ys := by
  funext j
  exact congrArg₂ (fun r s : ℝ => r / s)
    (perm.map (fun i => w i * b i * v i j)).sum_eq
    (perm.map (fun i => w i * b i)).sum_eq

theorem synchronized_permutation (A B : MatrixMap) (u r : I → Point) (b w : I → ℝ)
    (c₁ c₂ : ℝ) {xs ys : List I} (perm : xs.Perm ys)
    (ha : ∀ i, 0 < denominator A (u i)) (hr : ∀ i, 0 < denominator B (r i))
    (agree : ∀ i, image A (u i) = image B (r i))
    (hw : ∀ i, 0 < w i) (hb : ∀ i, 0 ≤ b i) (active : ∃ i ∈ xs, 0 < b i)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    image A (weightedPoint u b (referenceWeights A u w c₁) xs) =
    image B (weightedPoint r b (referenceWeights B r w c₂) ys) :=
  (synchronized A B u r b w c₁ c₂ xs ha hr agree hw hb active hc₁ hc₂).trans
    (congrArg (image B) (weighted_permutation r b _ perm))

#print axioms ratio_iff
#print axioms exchange_iff
#print axioms complete31
#print axioms complete40
#print axioms complete22
#print axioms lift_project
#print axioms vertex_image
#print axioms lift_of_projection
#print axioms project_raw
#print axioms raw_positive
#print axioms raw_transport
#print axioms transport_point
#print axioms synchronized
#print axioms weighted_permutation
#print axioms synchronized_permutation

end PolyHex.RealWeights
end
