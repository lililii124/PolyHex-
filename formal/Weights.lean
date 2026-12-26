import Std

/-!
  Algebra of the local weight constructions in Sections 7 and 8.
  W is the carrier of the positive weights. Multiplication and division
  return elements of W. All constructions and theorems are parametric
  in these operations and the elementary laws below.
-/

namespace PolyHex.Weights

structure Arithmetic (W : Type) where
  one : W
  mul : W → W → W
  div : W → W → W
  one_mul : ∀ x, mul one x = x
  comm : ∀ x y, mul x y = mul y x
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  cancel : ∀ c x y, mul x c = mul y c → x = y
  div_mul : ∀ x y, mul (div x y) y = x

structure Pair (W : Type) where
  a : W
  b : W

structure Triangle (W : Type) where
  e01 : W
  e02 : W
  e12 : W

/-- For opposite zero edges e and g, overE records the singleton
    weights on the two triangles containing e, in the order of g's
    endpoints. The order for overG is that of e's endpoints. -/
structure Piece (W : Type) where
  e : Pair W
  g : Pair W
  overE : Pair W
  overG : Pair W

variable {W : Type} (R : Arithmetic W)

def Exchange (w h : Pair W) : Prop :=
  R.div h.a w.a = R.div h.b w.b

def Admits (p : Piece W) : Prop :=
  Exchange R p.g p.overE ∨ Exchange R p.e p.overG

def AllAdmit : List (Piece W) → Prop
  | [] => True
  | p :: ps => Admits R p ∧ AllAdmit ps

theorem exchange_of_cross (w h : Pair W)
    (eq : R.mul h.a w.b = R.mul h.b w.a) : Exchange R w h := by
  unfold Exchange
  apply R.cancel (R.mul w.a w.b)
  rw [← R.assoc, R.div_mul, R.comm w.a w.b, ← R.assoc, R.div_mul]
  exact eq

theorem matched (w : Pair W) : Exchange R w w :=
  exchange_of_cross R w w (R.comm _ _)

theorem normalized (w : Pair W) :
    Exchange R w ⟨R.div w.a w.b, R.one⟩ := by
  apply exchange_of_cross
  change R.mul (R.div w.a w.b) w.b = R.mul R.one w.a
  rw [R.div_mul, R.one_mul]

private theorem all_append (xs ys : List (Piece W)) (hx : AllAdmit R xs)
    (hy : AllAdmit R ys) : AllAdmit R (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
    change Admits R x ∧ AllAdmit R xs at hx
    exact ⟨hx.1, ih hx.2⟩

/- Three A vertices, one B vertex and a prescribed center D on the A face. -/

structure Data31 (W : Type) where
  edges : Triangle (Pair W)
  atB : Triangle W
  atD : Triangle W

/-- Output order is A0A1BD, A0A2BD, A1A2BD. The only new zero edge is BD.
    The three numbers h0, h1, h2 belong to the shared triangles BDAi. -/
def pieces31 (p : Data31 W) : List (Piece W) :=
  let g : Pair W := ⟨p.atB.e01, p.atD.e01⟩
  let h0 := R.div p.edges.e02.a p.edges.e02.b
  let h1 := R.div p.edges.e12.a p.edges.e12.b
  let h2 := R.one
  [⟨p.edges.e01, g, ⟨p.atB.e01, p.atD.e01⟩, ⟨h0, h1⟩⟩,
   ⟨p.edges.e02, g, ⟨p.atB.e02, p.atD.e02⟩, ⟨h0, h2⟩⟩,
   ⟨p.edges.e12, g, ⟨p.atB.e12, p.atD.e12⟩, ⟨h1, h2⟩⟩]

theorem complete31 (p : Data31 W) :
    (pieces31 R p).length = 3 ∧ AllAdmit R (pieces31 R p) := by
  refine ⟨rfl, Or.inl ?_, Or.inr ?_, Or.inr ?_, trivial⟩
  · exact matched R ⟨p.atB.e01, p.atD.e01⟩
  · exact normalized R p.edges.e02
  · exact normalized R p.edges.e12

/-- Recover every boundary weight and check both occurrences of each
    internal singleton, including the common endpoint weights of BD. -/
def Trace31 (p : Data31 W) : List (Piece W) → Prop
  | [x,y,z] =>
    p.edges = ⟨x.e, y.e, z.e⟩ ∧
    p.atB = ⟨x.overE.a, y.overE.a, z.overE.a⟩ ∧
    p.atD = ⟨x.overE.b, y.overE.b, z.overE.b⟩ ∧
    x.g = y.g ∧ y.g = z.g ∧
    x.overG.a = y.overG.a ∧ x.overG.b = z.overG.a ∧ y.overG.b = z.overG.b
  | _ => False

theorem trace31 (p : Data31 W) : Trace31 p (pieces31 R p) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- Two A and two B vertices. The inserted point P has color A. -/

structure Plan22 (W : Type) where
  direct0 : Piece W
  direct1 : Piece W
  side0 : Data31 W
  side1 : Data31 W

/-- The original opposite edges of p are A0A1 and B0B1. For i = 0,1,
    hi specifies the singleton weights at B0,B1 on PAiBj. The fan on
    PA0A1 is specified once for both sides. -/
def plan22 (p : Piece W) (h0 h1 : Pair W) (fan : Triangle W) : Plan22 W :=
  let pa0 : Pair W := ⟨R.one, p.overG.a⟩
  let pa1 : Pair W := ⟨R.one, p.overG.b⟩
  let edges : Triangle (Pair W) := ⟨pa0, pa1, p.e⟩
  { direct0 := ⟨pa0, p.g, h0, ⟨R.one, p.overG.a⟩⟩
    direct1 := ⟨pa1, p.g, h1, ⟨R.one, p.overG.b⟩⟩
    side0 := ⟨edges, ⟨h0.a, h1.a, p.overE.a⟩, fan⟩
    side1 := ⟨edges, ⟨h0.b, h1.b, p.overE.b⟩, fan⟩ }

def pieces22 (s : Plan22 W) : List (Piece W) :=
  s.direct0 :: s.direct1 :: (pieces31 R s.side0 ++ pieces31 R s.side1)

/-- This construction does not require either exchange on p itself. -/
theorem complete22 (p : Piece W) (h0 h1 : Pair W) (fan : Triangle W) :
    let cells := pieces22 R (plan22 R p h0 h1 fan)
    cells.length = 8 ∧ AllAdmit R cells := by
  let s := plan22 R p h0 h1 fan
  refine ⟨rfl, Or.inr ?_, Or.inr ?_, ?_⟩
  · exact matched R s.direct0.e
  · exact matched R s.direct1.e
  · exact all_append R _ _ (complete31 R s.side0).2 (complete31 R s.side1).2

/-- Compare original weights, the shared face PB0B1, all four PAiBj,
    and the common PA0A1 fan, before applying trace31 on the two sides. -/
def Trace22 (p : Piece W) (s : Plan22 W) : Prop :=
  s.direct0.g = p.g ∧ s.direct1.g = p.g ∧
  s.direct0.overG.a = s.direct1.overG.a ∧
  p.overG = ⟨s.direct0.overG.b, s.direct1.overG.b⟩ ∧
  p.overE = ⟨s.side0.atB.e12, s.side1.atB.e12⟩ ∧
  s.side0.edges = ⟨s.direct0.e, s.direct1.e, p.e⟩ ∧
  s.side1.edges = s.side0.edges ∧
  s.direct0.overE = ⟨s.side0.atB.e01, s.side1.atB.e01⟩ ∧
  s.direct1.overE = ⟨s.side0.atB.e02, s.side1.atB.e02⟩ ∧
  s.side0.atD = s.side1.atD

theorem trace22 (p : Piece W) (h0 h1 : Pair W) (fan : Triangle W) :
    let s := plan22 R p h0 h1 fan
    Trace22 p s ∧ Trace31 s.side0 (pieces31 R s.side0) ∧
      Trace31 s.side1 (pieces31 R s.side1) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
   trace31 R _, trace31 R _⟩

/- Four vertices of one color. D is the center of ABC. -/

structure Data40 (W : Type) where
  abc : Triangle (Pair W)
  ea : Pair W
  eb : Pair W
  ec : Pair W
  fanABC : Triangle W
  fanEAB : Triangle W
  fanEAC : Triangle W
  fanEBC : Triangle W

/-- The three children are EABD, EACD and EBCD. In each child its odd
    vertex is D. The new singleton weights on DEA, DEB and DEC are a,b,c. -/
def plan40 (p : Data40 W) (a b c : W) : Triangle (Data31 W) :=
  ⟨⟨⟨p.ea, p.eb, p.abc.e01⟩, ⟨a,b,p.fanABC.e01⟩, p.fanEAB⟩,
   ⟨⟨p.ea, p.ec, p.abc.e02⟩, ⟨a,c,p.fanABC.e02⟩, p.fanEAC⟩,
   ⟨⟨p.eb, p.ec, p.abc.e12⟩, ⟨b,c,p.fanABC.e12⟩, p.fanEBC⟩⟩

def pieces40 (s : Triangle (Data31 W)) : List (Piece W) :=
  pieces31 R s.e01 ++ (pieces31 R s.e02 ++ pieces31 R s.e12)

theorem complete40 (p : Data40 W) (a b c : W) :
    let cells := pieces40 R (plan40 p a b c)
    cells.length = 9 ∧ AllAdmit R cells := by
  let s := plan40 p a b c
  exact ⟨rfl, all_append R _ _ (complete31 R s.e01).2
    (all_append R _ _ (complete31 R s.e02).2 (complete31 R s.e12).2)⟩

def Trace40 (p : Data40 W) (s : Triangle (Data31 W)) : Prop :=
  s.e01.edges = ⟨p.ea, p.eb, p.abc.e01⟩ ∧
  s.e02.edges = ⟨p.ea, p.ec, p.abc.e02⟩ ∧
  s.e12.edges = ⟨p.eb, p.ec, p.abc.e12⟩ ∧
  p.fanABC = ⟨s.e01.atB.e12, s.e02.atB.e12, s.e12.atB.e12⟩ ∧
  s.e01.atD = p.fanEAB ∧ s.e02.atD = p.fanEAC ∧ s.e12.atD = p.fanEBC ∧
  s.e01.atB.e01 = s.e02.atB.e01 ∧ s.e01.atB.e02 = s.e12.atB.e01 ∧
  s.e02.atB.e02 = s.e12.atB.e02

theorem trace40 (p : Data40 W) (a b c : W) :
    let s := plan40 p a b c
    Trace40 p s ∧ Trace31 s.e01 (pieces31 R s.e01) ∧
      Trace31 s.e02 (pieces31 R s.e02) ∧ Trace31 s.e12 (pieces31 R s.e12) :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    trace31 R _, trace31 R _, trace31 R _⟩

#print axioms exchange_of_cross
#print axioms matched
#print axioms normalized
#print axioms complete31
#print axioms trace31
#print axioms complete22
#print axioms trace22
#print axioms complete40
#print axioms trace40

end PolyHex.Weights
