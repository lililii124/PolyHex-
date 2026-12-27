import Init

/-!
Counting lemmas for Prism.md, General.md and Relay.md, Lean 4.14.0.
The input is the list of local colour profiles of the seed tetrahedra.
Geometry, admissibility of the profiles, and the existence of the two
complementary schedules are proved in the notes, outside this file.
-/

namespace PolyHex.PrismCounts

def reflect (upper rim : Nat) : Nat := 4 * upper + rim

def endCells : Nat :=
  reflect 12 6 + reflect 21 4 + reflect 20 6 + reflect 20 4

def cost : Nat :=
  2 * endCells + reflect 41 4 + reflect 51 6 + reflect 41 6 +
  2 * reflect 20 6 + 9 * reflect 20 6

theorem contents : endCells = 312 ∧ cost = 2 * 1059 := by decide

theorem perStar (faces pairs : Nat) (hp : faces = 2 * pairs) :
    cost * pairs = 1059 * faces := by
  rw [contents.2, hp]
  omega

def refine : Nat → Nat → Nat
  | n, 0 => n
  | n, r+1 => refine n r + 5

theorem rings (n r : Nat) : refine n r = n + 5*r := by
  induction r with
  | zero => simp [refine]
  | succ r ih => rw [refine, ih]; omega

/-- In the three-one case q and d are the numbers of original surface
triangles and marked edges. Different surface triangles in a nonflat
tetrahedron have different diagonals. -/
inductive Profile where
  | pure (d : Nat) (h : d ≤ 6)
  | three (q d : Nat) (h : q ≤ d) (k : d ≤ 3)
  | two (q d : Nat) (h : q ≤ d) (k : d ≤ 2)

def boundary : Profile → Nat
  | .pure .. => 0
  | .three q .. | .two q .. => q

/-- Total incidences from all odd patches before adding prescribed bases. -/
def initial : Profile → Nat
  | .pure d _ => 3 * (4 + 2*d)
  | .three _ d .. => 3 * (1+d) + 5 * (3+d)
  | .two _ d .. => 5 * (4+2*d)

/-- Added incidences when one child triangle per original face is
switched once over the two complementary schedules. -/
def increment : Profile → Nat
  | .pure .. => 4*3
  | .three .. => 3 + 3
  | .two .. => 4

theorem localSum (p : Profile) :
    2 * initial p + increment p + 6 * boundary p ≤ 108 := by
  cases p <;> simp [initial, increment, boundary] <;> omega

theorem maxFaces (p : Profile) :
    initial p + increment p + boundary p ≤ 60 := by
  cases p <;> simp [initial, increment, boundary] <;> omega

def total (weight : Profile → Nat) : List Profile → Nat
  | [] => 0
  | p :: ps => weight p + total weight ps

theorem scheduleSum (ps : List Profile) :
    2 * total initial ps + total increment ps + 6 * total boundary ps ≤ 108 * ps.length := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    simp only [total, List.length_cons]
    have h := localSum p
    omega

/-- The inequality is expressed without truncated subtraction. -/
theorem budget (ps : List Profile) (F A B : Nat)
    (count : total boundary ps = 2 * F)
    (schedules : A + B = 2 * (F + total initial ps) + total increment ps) :
    min A B + 5 * F ≤ 54 * ps.length ∧
    1059 * min A B + 5295 * F ≤ 57186 * ps.length := by
  have h := scheduleSum ps
  omega

/- New template counts and the cost of deleting the cheapest constraint
   on each remaining cycle.  A path needs no deletion.  The two explicit
   entries of a cycle allow parallel edges but exclude loops. -/
def endShort : Nat :=
  reflect 12 6 + reflect 16 4 + reflect 15 6 + reflect 15 4

def bridge : Nat :=
  reflect 24 6 + reflect 18 8 + reflect 26 4 + reflect 26 6 + reflect 20 6

def column : Nat := reflect 15 4

def transition (u v : Nat) : Nat := reflect (u+8) 6 + reflect (v+8) 8

theorem templateCounts :
    2*endShort + bridge + 3*column = 1182 ∧
    transition 5 10 = reflect 15 6 + 72 ∧
    2 * transition 5 5 = column + 172 ∧ reflect 26 4 ≤ bridge := by decide

inductive Strand where
  | path (weight : Nat)
  | cycle (a b : Nat) (others : List Nat)

def cheaper (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys => cheaper (min x y) ys

theorem cheaperBound (x : Nat) (xs : List Nat) : cheaper x xs ≤ x := by
  induction xs generalizing x with
  | nil => simp [cheaper]
  | cons y ys ih =>
    exact Nat.le_trans (ih (min x y)) (Nat.min_le_left x y)

def mass : Strand → Nat
  | .path n => n
  | .cycle a b xs => a + b + xs.foldr Nat.add 0

def charge : Strand → Nat
  | .path _ => 0
  | .cycle a b xs => cheaper (min a b) xs

def collect (f : Strand → Nat) : List Strand → Nat
  | [] => 0
  | s :: ss => f s + collect f ss

theorem half (ss : List Strand) : 2 * collect charge ss ≤ collect mass ss := by
  induction ss with
  | nil => simp [collect]
  | cons s ss ih =>
    simp only [collect]
    cases s with
    | path n => simp [charge, mass]; omega
    | cycle a b xs =>
      have h := cheaperBound (min a b) xs
      simp only [charge, mass]
      omega

/-- m pairs, d failed black equations and all remaining height components.
The measured cost can be lower if a cycle closes or a bridge is omitted. -/
theorem relayPairs (m d : Nat) (ss : List Strand) (hd : d ≤ m)
    (pool : collect mass ss + 344*d = (72+172+172)*m) :
    1182*m + 344*d + collect charge ss ≤ 781*(2*m) := by
  have h := half ss
  omega

theorem relayBudget (ps : List Profile) (F A B m d H : Nat) (ss : List Strand)
    (count : total boundary ps = 2*F)
    (schedules : A+B = 2*(F+total initial ps) + total increment ps)
    (pairs : 2*m = min A B) (hd : d ≤ m)
    (pool : collect mass ss + 344*d = (72+172+172)*m)
    (realized : H ≤ 1182*m+344*d+collect charge ss) :
    H + 3905*F ≤ 42174*ps.length := by
  have old := (budget ps F A B count schedules).1
  have cap := relayPairs m d ss hd pool
  omega

/- Combining the two global colourings of each local sphere. T is the
   number of spheres. a and b count the nonisolated vertices of the
   respective black equation graphs and i counts inactive vertices. -/
theorem bothColours (m T a b i d e H : Nat) (xs ys : List Strand)
    (vertices : a+b+i = 2*m+2*T) (inactive : 2*i ≤ 2*m)
    (forestA : a + 2*d ≤ 2*m) (forestB : b + 2*e ≤ 2*m)
    (poolA : collect mass xs + 344*d = 416*m)
    (poolB : collect mass ys + 344*e = 416*m)
    (choiceA : H ≤ 1182*m+344*d+collect charge xs)
    (choiceB : H ≤ 1182*m+344*e+collect charge ys) :
    H + 86*T ≤ 1519*m := by
  have l := half xs
  have r := half ys
  omega

theorem twoColourBudget (ps : List Profile) (F A B m H : Nat)
    (count : total boundary ps = 2*F)
    (schedules : A+B = 2*(F+total initial ps) + total increment ps)
    (pairs : 2*m = min A B) (stars : H + 86*ps.length ≤ 1519*m) :
    2*H + 7595*F ≤ 81854*ps.length := by
  have old := (budget ps F A B count schedules).1
  omega

/- The compact construction. Geometry and the combinatorial interpretation
   of these inequalities are in Axis.md, Weld.md, Rank.md and Pure.md. -/

theorem compactTemplates :
    10 + (68 + 66 - (4*10+4)) + 64 = 164 ∧
    10 + (68 + 64 - (4*10+2)) + 138 = 164 + 74 ∧
    reflect (16+10+3*5) 6 + 102 + 80 + 110 = 462 ∧
    486 + 3*64 - (4*10+4) = 634 ∧
    328 + 634 + 2*172 + 74 = 1380 ∧
    5 * (328+462) + 74 = 4024 := by decide

theorem higherRank (m a b i L r s : Nat)
    (vertices : a+b+i = 2*m+2) (slots : 2*i+L ≤ 2*m) (trivalent : 8 ≤ 3*L)
    (forestA : a ≤ 2*r) (forestB : b ≤ 2*s) :
    m+4 ≤ 4*max r s := by omega

/-- r forest edges and u other edges. At most j first-row repairs. -/
theorem compactForest (m r u j H : Nat) (rank : m+4 ≤ 4*r)
    (edges : r+u = m) (stationary : 2*j ≤ m)
    (costs : H ≤ (328+462)*r + (328+634+2*172)*u + 74*j) :
    H + 516 ≤ 1214*m := by omega

def credit : Profile → Nat
  | .pure d _ => 6*d-27
  | _ => 0

/-- At most three exceptional matched pairs per switched triangle. -/
theorem pureSaving (d t m bad H : Nat) (hd : d ≤ 6) (ht : t ≤ 4)
    (size : 2*m = 3*(4+2*d)+3*t) (exceptions : bad ≤ 3*t)
    (v : H ≤ 328*m + 1052*bad) (w : H + 516 ≤ 1214*m) :
    H + 516 + 607*credit (.pure d hd) ≤ 607*(2*m) := by
  simp only [credit]
  omega

theorem profileCredit (p : Profile) :
    2 * initial p + increment p ≤ 90 + 2 * credit p := by
  cases p <;> simp [initial, increment, credit] <;> omega

theorem sumCredit (ps : List Profile) :
    2 * total initial ps + total increment ps ≤
      90 * ps.length + 2 * total credit ps := by
  induction ps with
  | nil => simp [total]
  | cons p ps ih =>
    simp only [total, List.length_cons]
    have h := profileCredit p
    omega

theorem axisBudget (ps : List Profile) (F A B H : Nat)
    (schedules : A+B = 2*(F+total initial ps) + total increment ps)
    (stars : H + 516*ps.length + 607*total credit ps ≤ 607*min A B) :
    H ≤ 26799*ps.length + 607*F := by
  have h := sumCredit ps
  omega

theorem axisUniform (ps : List Profile) (F A B H : Nat)
    (schedules : A+B = 2*(F+total initial ps) + total increment ps)
    (stars : H + 516*ps.length + 607*total credit ps ≤ 607*min A B)
    (surface : 2*F ≤ 3*ps.length) :
    2*H ≤ 55419*ps.length := by
  have h := axisBudget ps F A B H schedules stars
  omega

#print axioms compactTemplates
#print axioms higherRank
#print axioms compactForest
#print axioms pureSaving
#print axioms axisBudget
#print axioms axisUniform
#print axioms bothColours
#print axioms twoColourBudget
#print axioms templateCounts
#print axioms half
#print axioms relayPairs
#print axioms relayBudget
#print axioms contents
#print axioms perStar
#print axioms rings
#print axioms maxFaces
#print axioms budget
end PolyHex.PrismCounts
