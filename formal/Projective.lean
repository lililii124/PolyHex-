import Init

/-! Transport of weighted templates in two projective charts. -/
namespace PolyHex.Projective

universe u v w t

/-- Only the following multiplicative and positivity laws of the scalars are used.
    Values can be signed. Division is used only with positive denominators. -/
structure Scalars (K : Type u) where
  mul : K → K → K
  div : K → K → K
  pos : K → Prop
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  comm : ∀ a b, mul a b = mul b a
  product : ∀ {a b}, pos a → pos b → pos (mul a b)
  quotient : ∀ {a b}, pos a → pos b → pos (div a b)
  div_mul : ∀ a {b}, pos b → mul (div a b) b = a
  cancel : ∀ {a b d}, pos d → mul a d = mul b d → a = b

variable {K : Type u} {V : Type v} {I : Type w} {J : Type t}

structure Space (F : Scalars K) (V : Type v) where
  zero : V
  add : V → V → V
  scale : K → V → V
  add_zero : ∀ x, add x zero = x
  scale_zero : ∀ k, scale k zero = zero
  scale_add : ∀ k x y, scale k (add x y) = add (scale k x) (scale k y)
  compose : ∀ a b x, scale a (scale b x) = scale (F.mul a b) x

variable {F : Scalars K}

structure Linear (H : Space F V) where
  map : V → V
  map_zero : map H.zero = H.zero
  map_add : ∀ x y, map (H.add x y) = H.add (map x) (map y)
  map_scale : ∀ k x, map (H.scale k x) = H.scale k (map x)

/-- The affine coordinates are obtained by dividing by the last coordinate. -/
structure Chart (H : Space F V) (J : Type t) where
  last : V → K
  coord : V → J → K
  last_scale : ∀ k x, last (H.scale k x) = F.mul k (last x)
  coord_scale : ∀ k x j, coord (H.scale k x) j = F.mul k (coord x j)
  add_positive : ∀ {x y}, F.pos (last x) → F.pos (last y) → F.pos (last (H.add x y))

variable {H : Space F V}

def value (C : Chart H J) (x : V) (j : J) : K := F.div (C.coord x j) (C.last x)

-- A common factor cancels in the coordinate ratio, even for a signed numerator.
theorem cancel_factor {c y : K} (x : K) (hc : F.pos c) (hy : F.pos y) :
    F.div (F.mul c x) (F.mul c y) = F.div x y := by
  apply F.cancel (F.product hc hy)
  rw [F.div_mul _ (F.product hc hy), ← F.assoc, F.comm (F.div x y) c,
      F.assoc, F.div_mul _ hy]

theorem normalize_scale (C : Chart H J) {c : K} {x : V}
    (hc : F.pos c) (hx : F.pos (C.last x)) (j : J) :
    value C (H.scale c x) j = value C x j := by
  unfold value
  rw [C.last_scale, C.coord_scale]
  exact cancel_factor _ hc hx

/-- A finite homogeneous sum. The template coordinates b and vertex weights
    w are separate. Zero template coordinates may be omitted from the list. -/
def weighted (H : Space F V) (v : I → V) (b w : I → K) : List I → V
  | [] => H.zero
  | i :: tail => H.add (H.scale (F.mul (w i) (b i)) (v i)) (weighted H v b w tail)

def pull (F : Scalars K) (c : K) (w d : I → K) (i : I) := F.div (F.mul c (w i)) (d i)

theorem pull_positive {c : K} {w d : I → K}
    (hc : F.pos c) (hw : ∀ i, F.pos (w i)) (hd : ∀ i, F.pos (d i)) (i : I) :
    F.pos (pull F c w d i) :=
  F.quotient (F.product hc (hw i)) (hd i)

/-- The inverse denominator is forced once the common factor is fixed. -/
theorem pull_unique {c : K} {w d r : I → K} (hd : ∀ i, F.pos (d i))
    (realizes : ∀ i, F.mul (r i) (d i) = F.mul c (w i)) (i : I) :
    r i = pull F c w d i := by
  apply F.cancel (hd i)
  unfold pull
  rw [F.div_mul _ (hd i), realizes]

theorem weighted_positive (C : Chart H J) {v : I → V} {b w : I → K}
    (hv : ∀ i, F.pos (C.last (v i))) (hb : ∀ i, F.pos (b i))
    (hw : ∀ i, F.pos (w i)) (is : List I) (nonempty : is ≠ []) :
    F.pos (C.last (weighted H v b w is)) := by
  induction is with
  | nil => exact False.elim (nonempty rfl)
  | cons i tail ih =>
    have head : F.pos (C.last (H.scale (F.mul (w i) (b i)) (v i))) := by
      rw [C.last_scale]
      exact F.product (F.product (hw i) (hb i)) (hv i)
    cases tail with
    | nil =>
      rw [weighted, weighted, H.add_zero]
      exact head
    | cons a rest =>
      rw [weighted]
      exact C.add_positive head (ih (by intro h; cases h))

theorem coefficient (c w b : K) {d : K} (hd : F.pos d) :
    F.mul (F.mul (F.div (F.mul c w) d) b) d = F.mul c (F.mul w b) := by
  rw [F.assoc, F.comm b d, ← F.assoc, F.div_mul _ hd, F.assoc]

/-- A sends each reference vertex u_i to d_i times its actual representative v_i.
    The proof works for arbitrary template coefficients, with no sum-to-one rule. -/
theorem transport (A : Linear H) {u v : I → V} {d : I → K}
    (images : ∀ i, A.map (u i) = H.scale (d i) (v i)) (hd : ∀ i, F.pos (d i))
    (b w : I → K) (c : K) (is : List I) :
    A.map (weighted H u b (pull F c w d) is) = H.scale c (weighted H v b w is) := by
  induction is with
  | nil => rw [weighted, weighted, A.map_zero, H.scale_zero]
  | cons i tail ih =>
    rw [weighted, weighted, A.map_add, A.map_scale, images, ih, H.scale_add,
        H.compose, H.compose]
    unfold pull
    rw [coefficient _ _ _ (hd i)]

-- The factor a permits normalizing the source representative before applying A.
theorem chart_value (C : Chart H J) (A : Linear H) {u v : I → V} {d : I → K}
    (images : ∀ i, A.map (u i) = H.scale (d i) (v i)) (hd : ∀ i, F.pos (d i))
    (b w : I → K) (is : List I) (mass : F.pos (C.last (weighted H v b w is)))
    {a c : K} (ha : F.pos a) (hc : F.pos c) (j : J) :
    value C (A.map (H.scale a (weighted H u b (pull F c w d) is))) j =
      value C (weighted H v b w is) j := by
  rw [A.map_scale, transport A images hd, H.compose]
  exact normalize_scale C (F.product ha hc) mass j

/-- The two charts may have different reference vertices, denominators,
    source normalizations and common weight factors. Their actual data agree. -/
theorem synchronized (C : Chart H J) (A B : Linear H)
    {u r v : I → V} {d e b w : I → K}
    (imagesA : ∀ i, A.map (u i) = H.scale (d i) (v i))
    (imagesB : ∀ i, B.map (r i) = H.scale (e i) (v i))
    (hd : ∀ i, F.pos (d i)) (he : ∀ i, F.pos (e i))
    (hv : ∀ i, F.pos (C.last (v i))) (hb : ∀ i, F.pos (b i)) (hw : ∀ i, F.pos (w i))
    (is : List I) (nonempty : is ≠ []) {a₁ a₂ c₁ c₂ : K}
    (ha₁ : F.pos a₁) (ha₂ : F.pos a₂) (hc₁ : F.pos c₁) (hc₂ : F.pos c₂) (j : J) :
    value C (A.map (H.scale a₁ (weighted H u b (pull F c₁ w d) is))) j =
    value C (B.map (H.scale a₂ (weighted H r b (pull F c₂ w e) is))) j := by
  have mass := weighted_positive C hv hb hw is nonempty
  exact (chart_value C A imagesA hd b w is mass ha₁ hc₁ j).trans
    (chart_value C B imagesB he b w is mass ha₂ hc₂ j).symm

#print axioms cancel_factor
#print axioms normalize_scale
#print axioms pull_positive
#print axioms pull_unique
#print axioms weighted_positive
#print axioms coefficient
#print axioms transport
#print axioms chart_value
#print axioms synchronized

namespace Control

/- Concrete homogeneous numerators. All denominators here are strictly
   positive. Comparing cross products avoids any rounded division. -/
structure Tuple where
  x : Nat
  y : Nat
  z : Nat
  last : Nat

-- The two actual endpoints have the common denominator 4.
def apex : Tuple := ⟨1, 2, 2, 4⟩
def center : Tuple := ⟨2, 2, 2, 4⟩

def add (p q : Tuple) : Tuple :=
  ⟨p.x + q.x, p.y + q.y, p.z + q.z, p.last + q.last⟩

def scale (a : Nat) (p : Tuple) : Tuple := ⟨a*p.x, a*p.y, a*p.z, a*p.last⟩

def Same (p q : Tuple) : Prop :=
  0 < p.last ∧ 0 < q.last ∧ p.x*q.last = q.x*p.last ∧
  p.y*q.last = q.y*p.last ∧ p.z*q.last = q.z*p.last

-- The template midpoint has equal barycentric coefficients. The factors
-- d₀, d₁ come from the map and r₀, r₁ are the reference weights.
def split (d₀ d₁ r₀ r₁ : Nat) :=
  add (scale r₀ (scale d₀ apex)) (scale r₁ (scale d₁ center))

def unadjusted := split 1 2 1 1
def actual := split 1 1 1 1
def adjusted := split 1 2 2 1

theorem negative_control :
    unadjusted = ⟨5,6,6,12⟩ ∧ actual = ⟨3,4,4,8⟩ ∧ ¬ Same unadjusted actual := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have hx : 5 * 8 = (3 * 12 : Nat) := h.2.2.1
  exact (by decide : 5 * 8 ≠ (3 * 12 : Nat)) hx

-- Reference weights (2,1) are twice (1,1/2).
theorem adjusted_control :
    adjusted = ⟨6,8,8,16⟩ ∧ Same adjusted actual :=
  ⟨rfl, Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl, rfl⟩

-- In the triangle with corners (0,0), (2,0), (0,2), the midpoint
-- of the median has barycentrics 2:1:1 before weighting.
def triangle (singleton i j : Nat) : Tuple :=
  add (scale singleton ⟨0,0,0,1⟩) (add (scale i ⟨2,0,0,1⟩) (scale j ⟨0,2,0,1⟩))

def node (h : Nat) := triangle (2*h) 1 1
def rim (h : Nat) := triangle (0*h) 1 1

theorem rim_does_not_fix_interior :
    (∀ h, rim h = ⟨2,2,0,2⟩) ∧
    Same (node 1) ⟨1,1,0,2⟩ ∧ Same (node 2) ⟨1,1,0,3⟩ ∧ ¬ Same (node 1) (node 2) := by
  refine ⟨?_, ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl, rfl⟩,
    ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, rfl, rfl, rfl⟩, ?_⟩
  · intro h
    unfold rim
    rw [Nat.zero_mul]
    rfl
  · intro h
    have hx : 2 * 6 = (2 * 4 : Nat) := h.2.2.1
    exact (by decide : 2 * 6 ≠ (2 * 4 : Nat)) hx

#print axioms negative_control
#print axioms adjusted_control
#print axioms rim_does_not_fix_interior

end Control

end PolyHex.Projective
