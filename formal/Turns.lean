import Init

/-! Exact integer certificates for the two pyramid turns in Section 4. -/
namespace PolyHex.Turns

structure Point where
  x : Int
  y : Int
  z : Int
  deriving BEq

def add (p q : Point) : Point := ⟨p.x+q.x, p.y+q.y, p.z+q.z⟩
def sub (p q : Point) : Point := ⟨p.x-q.x, p.y-q.y, p.z-q.z⟩
def scale (k : Int) (p : Point) : Point := ⟨k*p.x, k*p.y, k*p.z⟩
def height (p : Point) : Int := p.z - p.y

def det (a b c : Point) : Int :=
  a.x * (b.y*c.z - b.z*c.y) - a.y * (b.x*c.z - b.z*c.x) +
  a.z * (b.x*c.y - b.y*c.x)

structure Quad where
  a : Point
  b : Point
  c : Point
  d : Point
  deriving BEq

def corners (B : Quad) := [B.a, B.b, B.c, B.d]
def scaled (k : Int) (B : Quad) : Quad :=
  ⟨scale k B.a, scale k B.b, scale k B.c, scale k B.d⟩
def parallelogram (B : Quad) := add B.a B.c == add B.b B.d
def crossing (B : Quad) (w : Point) := det (sub B.b B.a) (sub B.d B.a) w
def side (B : Quad) (p : Point) := crossing B (sub p B.a)

def X : Quad := ⟨⟨-72,-72,0⟩, ⟨72,-72,0⟩, ⟨72,72,0⟩, ⟨-72,72,0⟩⟩
def R : Quad := ⟨⟨-6,-18,12⟩, ⟨6,-18,12⟩, ⟨6,-6,12⟩, ⟨-6,-6,12⟩⟩
def D : Quad := ⟨⟨-12,-52,20⟩, ⟨6,-54,18⟩, ⟨12,-44,28⟩, ⟨-6,-42,30⟩⟩

-- 11 times the homothety center, and 36 times the marked-face aperture.
def toR (p : Point) := add p ⟨0,-144,144⟩
def aperture36 (a b c : Point) : Quad :=
  let o := scale 12 (add a (add b c))
  let u := scale 2 (sub (scale 3 a) (add a (add b c)))
  let v := scale 3 (sub b c)
  ⟨add o u, add o v, sub o u, sub o v⟩

theorem initial_data :
    scaled 12 R = ⟨toR X.a, toR X.b, toR X.c, toR X.d⟩ ∧
    aperture36 X.a X.b ⟨0,0,72⟩ = scaled 36 D := ⟨rfl, rfl⟩

structure Row where
  w : Point
  m0 : Int
  m1 : Int
  m2 : Int
  m3 : Int
  numerator : Int
  denominator : Int

structure Turn where
  den : Int
  first : Row
  second : Row
  third : Row

def straight : Turn :=
  ⟨49, ⟨⟨6,-38,46⟩,14,7,14,21,6624,1⟩,
       ⟨⟨24,-44,16⟩,6,17,20,9,45216,7⟩,
       ⟨⟨-18,-30,-12⟩,29,25,15,19,3456,1⟩⟩

def shifted : Turn :=
  ⟨89, ⟨⟨-42,-66,12⟩,29,15,35,49,1728,1⟩,
       ⟨⟨-27,-11,43⟩,18,40,34,12,150624,89⟩,
       ⟨⟨66,-26,-14⟩,42,34,20,28,2304,1⟩⟩

-- All incoming coordinates have already been multiplied by the common denominator.
def advance (B : Quad) (r : Row) : Quad :=
  ⟨add B.a (scale r.m0 r.w), add B.b (scale r.m1 r.w),
   add B.c (scale r.m2 r.w), add B.d (scale r.m3 r.w)⟩

def U (s : Turn) := advance (scaled s.den R) s.first
def V (s : Turn) := advance (U s) s.second
def Y (s : Turn) := advance (V s) s.third

theorem exit_zero : Y straight = scaled 49 D := rfl
theorem exit_one : Y shifted = scaled 89 ⟨D.b, D.c, D.d, D.a⟩ := rfl

def checkRow (k : Int) (B : Quad) (r : Row) : Bool :=
  let delta := crossing B r.w
  [k, r.m0, r.m1, r.m2, r.m3, r.denominator, delta, height r.w].all (fun n => decide (0 < n)) &&
  r.m0 + r.m2 == r.m1 + r.m3 &&
  parallelogram B && parallelogram (advance B r) &&
  delta * r.denominator == r.numerator * k * k &&
  crossing (advance B r) r.w == delta

def checkRows (s : Turn) :=
  decide (0 < s.first.w.z) &&
  checkRow s.den (scaled s.den R) s.first &&
  checkRow s.den (U s) s.second &&
  checkRow s.den (V s) s.third

theorem positive_steps_and_determinants :
    checkRows straight = true ∧ checkRows shifted = true := ⟨rfl, rfl⟩

def inside (k : Int) (p : Point) : Bool :=
  decide (0 < p.z) && decide (p.z+p.x < 72*k) && decide (p.z-p.x < 72*k) &&
  decide (p.z+p.y < 72*k) && decide (p.z-p.y < 72*k)

def inExit (k : Int) (p : Point) : Bool :=
  decide (0 < p.z) && decide (p.z+p.x < 72*k) && decide (p.z-p.x < 72*k) &&
  decide (p.z+p.y < 72*k) && height p == 72*k

def bounds (k : Int) (p : Point) : Bool :=
  decide (-33*k < p.x) && decide (p.x < 18*k) &&
  decide (-44*k < p.y) && decide (p.y < -16*k) &&
  decide (14*k < p.z) && decide (p.z < 35*k)

def containment (s : Turn) : Bool :=
  let uv := corners (U s) ++ corners (V s)
  (corners (scaled s.den R) ++ uv).all (inside s.den) &&
  uv.all (bounds s.den) && (corners (Y s)).all (inExit s.den)

theorem containment_both :
    containment straight = true ∧ containment shifted = true := ⟨rfl, rfl⟩

-- Attainment and the corresponding inequality are both required.
def minimumAt (f : Point → Int) (L : List Point) (m : Int) :=
  L.any (fun p => f p == m) && L.all (fun p => decide (m ≤ f p))
def maximumAt (f : Point → Int) (L : List Point) (m : Int) :=
  L.any (fun p => f p == m) && L.all (fun p => decide (f p ≤ m))

def extrema (s : Turn) (lowZ highU lowV highUV : Int) : Bool :=
  let u := corners (U s)
  let v := corners (V s)
  maximumAt height (u ++ v) highUV &&
  minimumAt Point.z (u ++ v ++ corners (Y s)) lowZ &&
  maximumAt height u highU && minimumAt height v lowV &&
  decide (highU < lowV) && decide (12*s.den < lowZ)

theorem separation_extrema :
    extrema straight (18*49) (54*49) 3006 3258 = true ∧
    extrema shifted 1248 5424 5904 6168 = true := ⟨rfl, rfl⟩

def opposite (A B C : Quad) :=
  (corners A).all (fun p => decide (side B p < 0)) &&
  (corners B).all (fun p => side B p == 0) &&
  (corners C).all (fun p => decide (0 < side B p))

-- The same two strict separating planes work in both turns.
def separate (s : Turn) :=
  let k := s.den
  let x := scaled k X
  let r := scaled k R
  opposite x r (U s) && opposite r (U s) (V s) && opposite (U s) (V s) (Y s) &&
  (corners x ++ corners r).all (fun p => decide (p.z < 13*k)) &&
  (corners (U s) ++ corners (V s) ++ corners (Y s)).all (fun p => decide (13*k < p.z)) &&
  (corners r ++ corners (U s)).all (fun p => decide (height p < 61*k)) &&
  (corners (V s) ++ corners (Y s)).all (fun p => decide (61*k < height p))

theorem adjacent_and_nonadjacent :
    separate straight = true ∧ separate shifted = true := ⟨rfl, rfl⟩

#print axioms initial_data
#print axioms exit_zero
#print axioms exit_one
#print axioms positive_steps_and_determinants
#print axioms containment_both
#print axioms separation_extrema
#print axioms adjacent_and_nonadjacent

/- A coordinate-independent passage from the corner tests to finite convex
   hulls. S can be the reals, with positive addition and multiplication. -/

universe u v
variable {P : Type u} {S : Type v}

structure Mixing (P : Type u) (S : Type v) where
  segment : P → P → P → Prop
  pos : S → Prop
  plus : S → S → S
  times : S → S → S
  pos_add : ∀ {x y}, pos x → pos y → pos (plus x y)
  pos_mul : ∀ {x y}, pos x → pos y → pos (times x y)

-- A real affine form has this property with weights 1-t and t for 0<t<1.
def Combines (M : Mixing P S) (f : P → S) : Prop :=
  ∀ x y z, M.segment x y z → ∃ a b, M.pos a ∧ M.pos b ∧
    f z = M.plus (M.times a (f x)) (M.times b (f y))

inductive Hull (M : Mixing P S) (embed : Point → P) (vs : List Point) : P → Prop
  | corner (p : Point) : p ∈ vs → Hull M embed vs (embed p)
  | mix {x y z} : Hull M embed vs x → Hull M embed vs y → M.segment x y z →
      Hull M embed vs z

variable {M : Mixing P S} {embed : Point → P}

theorem positive_on_hull {f : P → S} {vs : List Point} (aff : Combines M f)
    (vertices : ∀ p, p ∈ vs → M.pos (f (embed p))) {z} (h : Hull M embed vs z) :
    M.pos (f z) := by
  induction h with
  | corner p hp => exact vertices p hp
  | mix _ _ segment hx hy =>
    obtain ⟨a, b, ha, hb, eq⟩ := aff _ _ _ segment
    rw [eq]
    exact M.pos_add (M.pos_mul ha hx) (M.pos_mul hb hy)

private theorem both {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> cases h
  exact ⟨rfl, rfl⟩

private theorem all_at {vs : List Point} {test : Point → Bool}
    (ok : vs.all test = true) {x} (hx : x ∈ vs) : test x = true := by
  induction hx with
  | head => exact (both ok).1
  | tail _ _ ih => exact ih (both ok).2

/-- The low and high functions model the two signed distances to a plane,
    up to a positive scale. Their sign conditions concern individual integer
    points, without any assumption about frusta or convex hulls. -/
structure Plane (M : Mixing P S) (embed : Point → P) (coord : Point → Int)
    (level : Int) where
  low : P → S
  high : P → S
  low_affine : Combines M low
  high_affine : Combines M high
  below : ∀ p, coord p < level → M.pos (low (embed p))
  above : ∀ p, level < coord p → M.pos (high (embed p))
  incompatible : ∀ z, M.pos (low z) → M.pos (high z) → False

def Apart (M : Mixing P S) (embed : Point → P) (a b : List Point) : Prop :=
  ∀ z, Hull M embed a z → Hull M embed b z → False

theorem separated_hulls {a b : List Point} {coord : Point → Int} {level : Int}
    (plane : Plane M embed coord level)
    (low : a.all (fun p => decide (coord p < level)) = true)
    (high : b.all (fun p => decide (level < coord p)) = true) :
    Apart M embed a b := by
  intro z ha hb
  have h₁ := positive_on_hull plane.low_affine
    (fun p hp => plane.below p (of_decide_eq_true (all_at low hp))) ha
  have h₂ := positive_on_hull plane.high_affine
    (fun p hp => plane.above p (of_decide_eq_true (all_at high hp))) hb
  exact plane.incompatible z h₁ h₂

def NoRemoteContacts (M : Mixing P S) (embed : Point → P) (s : Turn) : Prop :=
  let x := corners (scaled s.den X)
  let r := corners (scaled s.den R)
  let u := corners (U s)
  let v := corners (V s)
  let y := corners (Y s)
  Apart M embed (x ++ r) (u ++ v ++ y) ∧ Apart M embed (r ++ u) (v ++ y)

theorem hulls_of_turn (s : Turn) (checked : separate s = true)
    (zPlane : Plane M embed Point.z (13*s.den)) (hPlane : Plane M embed height (61*s.den)) :
    NoRemoteContacts M embed s := by
  unfold separate at checked
  obtain ⟨rest, hHigh⟩ := both checked
  obtain ⟨rest, hLow⟩ := both rest
  obtain ⟨rest, zHigh⟩ := both rest
  obtain ⟨_, zLow⟩ := both rest
  exact ⟨separated_hulls zPlane zLow zHigh, separated_hulls hPlane hLow hHigh⟩

theorem both_turns {e₀ e₁ : Point → P}
    (z₀ : Plane M e₀ Point.z (13*49)) (h₀ : Plane M e₀ height (61*49))
    (z₁ : Plane M e₁ Point.z (13*89)) (h₁ : Plane M e₁ height (61*89)) :
    NoRemoteContacts M e₀ straight ∧ NoRemoteContacts M e₁ shifted :=
  ⟨hulls_of_turn straight adjacent_and_nonadjacent.1 z₀ h₀,
   hulls_of_turn shifted adjacent_and_nonadjacent.2 z₁ h₁⟩

#print axioms positive_on_hull
#print axioms separated_hulls
#print axioms hulls_of_turn
#print axioms both_turns

end PolyHex.Turns
